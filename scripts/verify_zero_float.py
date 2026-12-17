#!/usr/bin/env python3
"""Zero-float exact integer/rational verification certificate for:
Complete Monotonicity Phase Diagram of Renyi Multi-Entropy.

Strict AST=(0,0,0,0): no float literals, no float() calls, no numpy/scipy/math,
and no Python '/' division operators. All matrix operations, pivoted LDL^T PSD
decompositions, loop polynomials, Z[S_n] expansions, SU(3) transfer-matrix
traces, brute-force 8-copy Z_2^(4) cross-checks, and Jansma (q=4, n=3) checks
use exact Python integers and fractions.Fraction arithmetic.
"""

import ast
import json
import os
from fractions import Fraction


def assert_ast_zero_float(filepath):
    with open(filepath, "r", encoding="utf-8") as f:
        tree = ast.parse(f.read(), filename=filepath)
    float_lits = 0
    float_calls = 0
    bad_imports = 0
    raw_divs = 0
    banned = {"numpy", "scipy", "math", "cmath", "mpmath", "decimal"}
    for node in ast.walk(tree):
        if isinstance(node, ast.Constant) and isinstance(node.value, float):
            float_lits += 1
        elif isinstance(node, ast.Call):
            if isinstance(node.func, ast.Name) and node.func.id == "float":
                float_calls += 1
        elif isinstance(node, ast.Import):
            for alias in node.names:
                if alias.name.split(".")[0] in banned:
                    bad_imports += 1
        elif isinstance(node, ast.ImportFrom):
            if node.module and node.module.split(".")[0] in banned:
                bad_imports += 1
        elif isinstance(node, ast.BinOp) and isinstance(node.op, ast.Div):
            raw_divs += 1
    assert (float_lits, float_calls, bad_imports, raw_divs) == (0, 0, 0, 0), (
        f"AST check failed: {(float_lits, float_calls, bad_imports, raw_divs)}"
    )
    return (float_lits, float_calls, bad_imports, raw_divs)


def q_div(a, b):
    """Exact rational division without Python '/' operator (avoids int/int -> float)."""
    fa = a if isinstance(a, Fraction) else Fraction(a)
    fb = b if isinstance(b, Fraction) else Fraction(b)
    assert fb != 0
    return Fraction(fa.numerator * fb.denominator, fa.denominator * fb.numerator)


# ---------------------------------------------------------------------------
# Exact rational / integer linear algebra helpers
# ---------------------------------------------------------------------------

def exact_isqrt(n):
    assert n >= 0
    if n == 0:
        return 0
    x = n
    y = (x + 1) // 2
    while y < x:
        x = y
        y = (x + n // x) // 2
    assert x * x == n, f"{n} is not a perfect square"
    return x


def mat_mul_Q(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[Fraction(0) for _ in range(n)] for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for r in range(k):
            air = Ai[r]
            if air:
                Br = B[r]
                for j in range(n):
                    if Br[j]:
                        Ci[j] += air * Br[j]
    return C


def mat_mul_Z(A, B):
    m = len(A)
    k = len(B)
    n = len(B[0])
    C = [[0 for _ in range(n)] for _ in range(m)]
    for i in range(m):
        Ai = A[i]
        Ci = C[i]
        for r in range(k):
            air = Ai[r]
            if air:
                Br = B[r]
                for j in range(n):
                    if Br[j]:
                        Ci[j] += air * Br[j]
    return C


def mat_transpose(A):
    m = len(A)
    n = len(A[0])
    return [[A[i][j] for i in range(m)] for j in range(n)]


def mat_trace(A):
    return sum(A[i][i] for i in range(len(A)))


def exact_psd_ldl_pivoted(M):
    """Verify symmetric PSD over Q via exact pivoted LDL^T elimination.
    Returns (is_psd, rank, positive_pivots).
    """
    n = len(M)
    for i in range(n):
        for j in range(n):
            if M[i][j] != M[j][i]:
                return (False, -1, [])
    A = [[Fraction(M[i][j]) for j in range(n)] for i in range(n)]
    pivots = []
    for k in range(n):
        best = k
        for i in range(k + 1, n):
            if A[i][i] > A[best][best]:
                best = i
        if best != k:
            A[k], A[best] = A[best], A[k]
            for row in A:
                row[k], row[best] = row[best], row[k]
        piv = A[k][k]
        if piv < 0:
            return (False, -1, pivots)
        if piv == 0:
            for i in range(k, n):
                for j in range(k, n):
                    if A[i][j] != 0:
                        return (False, -1, pivots)
            break
        pivots.append(piv)
        row_k = A[k][:]
        for i in range(k + 1, n):
            factor = q_div(row_k[i], piv)
            if factor != 0:
                for j in range(k + 1, n):
                    A[i][j] -= factor * row_k[j]
            A[i][k] = Fraction(0)
            A[k][i] = Fraction(0)
    return (True, len(pivots), pivots)


# ---------------------------------------------------------------------------
# Theorem 1: Exact rational M_cut = L^T L verification for q=4 (n=2)
# ---------------------------------------------------------------------------

def verify_theorem1():
    results = {}

    def analyze_q4_n2(name, psi_dict, dims):
        dA, dB, dC, dD = dims
        norm_sq = sum(v * v for v in psi_dict.values())

        # Contract B within each copy: T[a, ap, c, cp, d, dp]
        T = {}
        for (a, b, c, d), v1 in psi_dict.items():
            for (ap, bp, cp, dp), v2 in psi_dict.items():
                if b == bp:
                    key = (a, ap, c, cp, d, dp)
                    T[key] = T.get(key, 0) + v1 * v2

        # Build face-0 tensor L of size dC^4 x dD^4
        rows = dC ** 4
        cols = dD ** 4
        L = [[Fraction(0) for _ in range(cols)] for _ in range(rows)]
        for (a0, a1, c0, c0p, d0, d0p), t1 in T.items():
            for (b0, b1, c1, c1p, d1, d1p), t2 in T.items():
                if b0 == a1 and b1 == a0:
                    r_idx = ((c0 * dC + c0p) * dC + c1) * dC + c1p
                    c_idx = ((d0 * dD + d0p) * dD + d1) * dD + d1p
                    L[r_idx][c_idx] += Fraction(t1 * t2, norm_sq * norm_sq)

        LT = mat_transpose(L)
        M_cut = mat_mul_Q(LT, L)
        is_psd, rank, _ = exact_psd_ldl_pivoted(M_cut)
        assert is_psd, f"{name}: M_cut not PSD!"
        Z2_3 = mat_trace(M_cut)
        Z2_4 = mat_trace(mat_mul_Q(M_cut, M_cut))

        # Independent direct computation of Z_2^(3)(A:B:CD)
        dCD = dC * dD
        T3 = {}
        for (a, b, c, d), v1 in psi_dict.items():
            e1 = c * dD + d
            for (ap, bp, cp, dp), v2 in psi_dict.items():
                if b == bp:
                    e2 = cp * dD + dp
                    key = (a, ap, e1, e2)
                    T3[key] = T3.get(key, 0) + v1 * v2
        R3 = {}
        for (a0, a1, e0, e0p), t1 in T3.items():
            for (b0, b1, e1, e1p), t2 in T3.items():
                if b0 == a1 and b1 == a0:
                    key = (e0, e1, e0p, e1p)
                    R3[key] = R3.get(key, 0) + t1 * t2
        Z2_3_direct_num = 0
        for (e0, e1, f0, f1), val in R3.items():
            Z2_3_direct_num += val * R3.get((f0, f1, e0, e1), 0)
        Z2_3_direct = Fraction(Z2_3_direct_num, norm_sq ** 4)

        assert Z2_3 == Z2_3_direct, f"{name}: Tr(M_cut)={Z2_3} != direct {Z2_3_direct}"

        # Independent direct Z_2^(4)(A:B:C:D) via codimension-1 slice H_slice (without M_cut = L^T L):
        # 4 copies (x1, x3) in Z_2^2 on H_0={x4=0}; B unshifted, A shifts x1, C shifts x3, D open!
        # First build row pairs (x3=0 and x3=1) contracting A along x1 -> P[c0,c0p,c1,c1p, d0,d0p,d1,d1p]
        # Then contract C between x3=0 and x3=1 directly into H_slice[(d0,d1,d2,d3),(dp0,dp1,dp2,dp3)]
        # and sum H_slice[D, Dp] * H_slice[Dp, D] over all D, Dp in {0..dD-1}^4 (raw 8-copy Z_2^3 sum)!
        if dA == 2 and dB == 2 and dC == 2 and dD == 2 and name in ("cluster_C4", "generic_rational_q4"):
            # Direct sparse contraction of H_slice[(d0,d1,d2,d3), (dp0,dp1,dp2,dp3)]
            # Copy indexing on H_0 = Z_2^2: 0=(0,0), 1=(1,0), 2=(0,1), 3=(1,1)
            # Inside H_0: B unshifted; A contracts 0<->1 and 2<->3; C contracts 0<->2 and 1<->3.
            P_pair = {}
            for (a0, a1, c0, c0p, d0, d0p), t1 in T.items():
                for (b0, b1, c1, c1p, d1, d1p), t2 in T.items():
                    if b0 == a1 and b1 == a0:
                        k = (c0, c0p, c1, c1p, d0, d0p, d1, d1p)
                        P_pair[k] = P_pair.get(k, 0) + t1 * t2
            # Group P_pair by (c0, c0p, c1, c1p)
            by_c = {}
            for (c0, c0p, c1, c1p, d0, d0p, d1, d1p), val in P_pair.items():
                by_c.setdefault((c0, c0p, c1, c1p), []).append(((d0, d1), (d0p, d1p), val))
            H_sl = {}
            for (c0, c0p, c1, c1p), lst0 in by_c.items():
                # C contracts 0<->2 and 1<->3: c0p(row0)=c2(row1), c0(row0)=c2p(row1), c1p=c3, c1=c3p
                lst1 = by_c.get((c0p, c0, c1p, c1), [])
                for (d0, d1), (d0p, d1p), v0 in lst0:
                    for (d2, d3), (d2p, d3p), v1 in lst1:
                        D_ket = (d0, d1, d2, d3)
                        D_bra = (d0p, d1p, d2p, d3p)
                        H_sl[(D_ket, D_bra)] = H_sl.get((D_ket, D_bra), 0) + v0 * v1
            Z2_4_direct_num = 0
            for (Dk, Db), val in H_sl.items():
                Z2_4_direct_num += val * H_sl.get((Db, Dk), 0)
            Z2_4_direct = Fraction(Z2_4_direct_num, norm_sq ** 8)
            assert Z2_4 == Z2_4_direct, f"{name}: Tr(M_cut^2)={Z2_4} != direct {Z2_4_direct}"

        assert Z2_4 > 0 and Z2_4 <= Z2_3 * Z2_3, f"{name}: inequality failed"
        assert Z2_3 * Z2_3 <= rank * Z2_4, f"{name}: Cauchy-Schwarz rank bound failed"

        # Check whether I(C:D) = 0 (i.e. rho_CD == rho_C otimes rho_D)
        rho_CD = [[Fraction(0) for _ in range(dCD)] for _ in range(dCD)]
        for (a, b, c, d), v1 in psi_dict.items():
            for (ap, bp, cp, dp), v2 in psi_dict.items():
                if a == ap and b == bp:
                    rho_CD[c * dD + d][cp * dD + dp] += Fraction(v1 * v2, norm_sq)
        rho_C = [
            [sum(rho_CD[c * dD + d][cp * dD + d] for d in range(dD)) for cp in range(dC)]
            for c in range(dC)
        ]
        rho_D = [
            [sum(rho_CD[c * dD + d][c * dD + dp] for c in range(dC)) for dp in range(dD)]
            for d in range(dD)
        ]
        rho_prod = [
            [rho_C[c][cp] * rho_D[d][dp] for cp in range(dC) for dp in range(dD)]
            for c in range(dC) for d in range(dD)
        ]
        i_cd_zero = (rho_CD == rho_prod)

        return {
            "Z2_3": str(Z2_3),
            "Z2_4": str(Z2_4),
            "ratio_Z2_4_over_Z2_3_sq": str(q_div(Z2_4, Z2_3 * Z2_3)),
            "M_cut_psd": is_psd,
            "rank_M_cut": rank,
            "I_CD_vanishes": i_cd_zero,
        }

    results["product_0000"] = analyze_q4_n2("product_0000", {(0, 0, 0, 0): 1}, (2, 2, 2, 2))
    assert results["product_0000"]["ratio_Z2_4_over_Z2_3_sq"] == "1"
    assert results["product_0000"]["rank_M_cut"] == 1

    results["bell_CD"] = analyze_q4_n2("bell_CD", {(0, 0, 0, 0): 1, (0, 0, 1, 1): 1}, (2, 2, 2, 2))
    assert results["bell_CD"]["ratio_Z2_4_over_Z2_3_sq"] == "1/16"
    assert results["bell_CD"]["rank_M_cut"] == 16

    c4_dict = {}
    for a in range(2):
        for b in range(2):
            for c in range(2):
                for d in range(2):
                    c4_dict[(a, b, c, d)] = -1 if ((c * a + a * b + b * d) & 1) else 1
    results["cluster_C4"] = analyze_q4_n2("cluster_C4", c4_dict, (2, 2, 2, 2))
    assert results["cluster_C4"]["I_CD_vanishes"] is True
    assert results["cluster_C4"]["Z2_3"] == "1/16"
    assert results["cluster_C4"]["Z2_4"] == "1/512"
    assert results["cluster_C4"]["ratio_Z2_4_over_Z2_3_sq"] == "1/2"
    assert results["cluster_C4"]["rank_M_cut"] == 2

    results["GHZ_4"] = analyze_q4_n2("GHZ_4", {(0, 0, 0, 0): 1, (1, 1, 1, 1): 1}, (2, 2, 2, 2))
    assert results["GHZ_4"]["Z2_3"] == "1/8"
    assert results["GHZ_4"]["Z2_4"] == "1/128"
    assert results["GHZ_4"]["ratio_Z2_4_over_Z2_3_sq"] == "1/2"

    gen_dict = {
        (0, 0, 0, 0): 3, (0, 1, 0, 1): -2, (1, 0, 1, 0): 1,
        (1, 1, 1, 1): 4, (0, 0, 1, 1): 1, (1, 0, 0, 1): -1,
    }
    results["generic_rational_q4"] = analyze_q4_n2("generic_rational_q4", gen_dict, (2, 2, 2, 2))

    # 6. Exact q=3 divisibility attainment witness |psi_{r=2, t=3}> on C^3 x C^2 x C^6 (r_B=2, r_C=6=2*3):
    # |psi_{2,3}> = (1/sqrt(6)) sum_{i=0..1} sum_{a=0..2} |a>_A |i>_B |3i + a>_C.
    # Uniform gauge g_A = 0: L[(i, ip), (c, cp)] = (rho_BC)_{(i,c), (ip,cp)}.
    r_b, t_a = 2, 3
    r_c = r_b * t_a
    L_div = [[Fraction(0) for _ in range(r_c * r_c)] for _ in range(r_b * r_b)]
    for i in range(r_b):
        for ip in range(r_b):
            for a in range(t_a):
                c = i * t_a + a
                cp = ip * t_a + a
                L_div[i * r_b + ip][c * r_c + cp] += Fraction(1, r_b * t_a)
    LLt = mat_mul_Q(L_div, mat_transpose(L_div))
    expected_diag = Fraction(1, r_b * r_b * t_a)
    for row_i in range(r_b * r_b):
        for col_j in range(r_b * r_b):
            assert LLt[row_i][col_j] == (expected_diag if row_i == col_j else Fraction(0))
    Z2_2_div = mat_trace(LLt)
    Z2_3_div = mat_trace(mat_mul_Q(LLt, LLt))
    assert Z2_2_div == Fraction(1, t_a)
    assert Z2_3_div == Fraction(1, r_b * r_b * t_a * t_a)
    results["q3_divisibility_r2_s6"] = {
        "r_B": r_b,
        "r_C": r_c,
        "Z2_2": str(Z2_2_div),
        "Z2_3": str(Z2_3_div),
        "ratio_Z2_3_over_Z2_2_sq": str(q_div(Z2_3_div, Z2_2_div * Z2_2_div)),
        "LLt_proportional_to_I4": True,
    }
    return results


# ---------------------------------------------------------------------------
# Theorem 2: Exact rational contraction Z_n^(3) = Tr((Lambda W)^n) & I - W^T W >= 0
# ---------------------------------------------------------------------------

def verify_theorem2():
    results = {}

    def check_state(name, psi_dict, dims, n_val):
        dA, dB, dC = dims
        norm_sq = sum(v * v for v in psi_dict.values())
        Psi = [[Fraction(0) for _ in range(dB * dC)] for _ in range(dA)]
        for (a, b, c), val in psi_dict.items():
            Psi[a][b * dC + c] = Fraction(val)

        rho_A = [
            [q_div(sum(Psi[a][bc] * Psi[ap][bc] for bc in range(dB * dC)), norm_sq) for ap in range(dA)]
            for a in range(dA)
        ]
        for a in range(dA):
            for ap in range(dA):
                if a != ap:
                    assert rho_A[a][ap] == 0

        support = [a for a in range(dA) if rho_A[a][a] > 0]
        rA = len(support)
        V = [[Fraction(0) for _ in range(rA)] for _ in range(dB * dC)]
        lam = []
        for idx, a in enumerate(support):
            lam.append(rho_A[a][a])
            row_nsq = sum(Psi[a][bc] * Psi[a][bc] for bc in range(dB * dC))
            assert row_nsq.denominator == 1
            rt = exact_isqrt(row_nsq.numerator)
            for bc in range(dB * dC):
                V[bc][idx] = q_div(Psi[a][bc], rt)

        VtV = mat_mul_Q(mat_transpose(V), V)
        for i in range(rA):
            for j in range(rA):
                assert VtV[i][j] == (Fraction(1) if i == j else Fraction(0))

        G = {}
        for i in range(rA):
            for j in range(rA):
                G[(i, j)] = [
                    [sum(V[b * dC + c][i] * V[b * dC + cp][j] for b in range(dB)) for cp in range(dC)]
                    for c in range(dC)
                ]

        D = rA ** n_val
        tuples = []
        for idx in range(D):
            t = []
            tmp = idx
            for _ in range(n_val):
                t.append(tmp % rA)
                tmp //= rA
            tuples.append(tuple(t))

        W = [[Fraction(0) for _ in range(D)] for _ in range(D)]
        for r_idx, it in enumerate(tuples):
            for c_idx, jt in enumerate(tuples):
                prod = G[(it[0], jt[0])]
                for y in range(1, n_val):
                    prod = mat_mul_Q(prod, G[(it[y], jt[y])])
                W[r_idx][c_idx] = mat_trace(prod)

        WtW = mat_mul_Q(mat_transpose(W), W)
        I_minus_WtW = [
            [(Fraction(1) if i == j else Fraction(0)) - WtW[i][j] for j in range(D)]
            for i in range(D)
        ]
        is_contraction, _, _ = exact_psd_ldl_pivoted(I_minus_WtW)
        assert is_contraction, f"{name}: I - W^T W not PSD!"

        LW = [[Fraction(0) for _ in range(D)] for _ in range(D)]
        for r_idx, it in enumerate(tuples):
            lam_prod = Fraction(1)
            for a in it:
                lam_prod *= lam[a]
            for c_idx in range(D):
                LW[r_idx][c_idx] = lam_prod * W[r_idx][c_idx]

        P = LW
        for _ in range(n_val - 1):
            P = mat_mul_Q(P, LW)
        Zn_contraction = mat_trace(P)

        # Independent direct rho_BC transfer matrix
        rho_BC = [[Fraction(0) for _ in range(dB * dC)] for _ in range(dB * dC)]
        for (a, b, c), v1 in psi_dict.items():
            for (ap, bp, cp), v2 in psi_dict.items():
                if a == ap:
                    rho_BC[b * dC + c][bp * dC + cp] += Fraction(v1 * v2, norm_sq)
        K = {}
        for b in range(dB):
            for bp in range(dB):
                K[(b, bp)] = [[rho_BC[b * dC + c][bp * dC + cp] for cp in range(dC)] for c in range(dC)]
        DB = dB ** n_val
        btuples = []
        for idx in range(DB):
            t = []
            tmp = idx
            for _ in range(n_val):
                t.append(tmp % dB)
                tmp //= dB
            btuples.append(tuple(t))
        T_mat = [[Fraction(0) for _ in range(DB)] for _ in range(DB)]
        for r_idx, bt in enumerate(btuples):
            for c_idx, btp in enumerate(btuples):
                prod = K[(bt[0], btp[0])]
                for y in range(1, n_val):
                    prod = mat_mul_Q(prod, K[(bt[y], btp[y])])
                T_mat[r_idx][c_idx] = mat_trace(prod)
        TP = T_mat
        for _ in range(n_val - 1):
            TP = mat_mul_Q(TP, T_mat)
        Zn_direct = mat_trace(TP)

        assert Zn_contraction == Zn_direct, f"{name}: {Zn_contraction} != {Zn_direct}"

        tr_rhoA_n = sum(la ** n_val for la in lam)
        bound = tr_rhoA_n ** n_val
        assert abs(Zn_contraction) <= bound, f"{name}: bound violated!"

        return {
            "n": n_val,
            "Z_n_3": str(Zn_contraction),
            "bound_Tr_rhoA_n_pow_n": str(bound),
            "saturated": (Zn_contraction == bound),
            "W_contraction_psd_verified": is_contraction,
        }

    ghz3 = {(0, 0, 0): 1, (1, 1, 1): 1}
    results["GHZ3_n2"] = check_state("GHZ3_n2", ghz3, (2, 2, 2), 2)
    results["GHZ3_n3"] = check_state("GHZ3_n3", ghz3, (2, 2, 2), 3)
    assert results["GHZ3_n2"]["Z_n_3"] == "1/8" and results["GHZ3_n2"]["bound_Tr_rhoA_n_pow_n"] == "1/4"
    assert results["GHZ3_n3"]["Z_n_3"] == "1/256" and results["GHZ3_n3"]["bound_Tr_rhoA_n_pow_n"] == "1/64"

    star_state = {(0, 0, 0): 2, (1, 0, 1): 2, (2, 1, 0): 1, (3, 1, 1): 1}
    results["star_I_BC_zero_n2"] = check_state("star_n2", star_state, (4, 2, 2), 2)
    results["star_I_BC_zero_n3"] = check_state("star_n3", star_state, (4, 2, 2), 3)
    assert results["star_I_BC_zero_n2"]["saturated"] is True
    assert results["star_I_BC_zero_n3"]["saturated"] is True

    pyth_state = {(0, 0, 1): 3, (0, 1, 0): 4, (1, 0, 0): 3, (1, 1, 1): 4}
    results["pythagorean_n2"] = check_state("pyth_n2", pyth_state, (2, 2, 2), 2)
    results["pythagorean_n3"] = check_state("pyth_n3", pyth_state, (2, 2, 2), 3)
    assert results["pythagorean_n2"]["saturated"] is False
    assert results["pythagorean_n3"]["saturated"] is False

    return results


# ---------------------------------------------------------------------------
# Theorem 3: Exact integer loop polynomials P_2, P_3, P_4 and T_5^5 = -21264
# ---------------------------------------------------------------------------

def exact_loop_poly_coeffs(n):
    N = n * n
    coeffs = [0] * (2 * N + 1)
    for mask in range(1 << N):
        visited = [False] * (2 * N)
        cyc = 0
        for start in range(2 * N):
            if not visited[start]:
                cyc += 1
                cur = start
                while not visited[cur]:
                    visited[cur] = True
                    t = cur & 1
                    idx = cur >> 1
                    x, y = divmod(idx, n)
                    swapped = (mask >> idx) & 1
                    nt = t ^ swapped
                    if nt == 0:
                        nx, ny = (x + 1) % n, y
                    else:
                        nx, ny = x, (y + 1) % n
                    cur = ((nx * n + ny) << 1) | nt
        sign = -1 if (mask.bit_count() & 1) else 1
        coeffs[cyc] += sign
    while len(coeffs) > 1 and coeffs[-1] == 0:
        coeffs.pop()
    return coeffs


def eval_poly_Z(coeffs, d):
    val = 0
    for c in reversed(coeffs):
        val = val * d + c
    return val


def exact_transfer_trace_Z(n, d):
    D = d ** n
    K = {}
    for a in range(d):
        for ap in range(d):
            K[(a, ap)] = [
                [(1 if (a == ap and b == bp) else 0) - (1 if (a == bp and b == ap) else 0)
                 for bp in range(d)]
                for b in range(d)
            ]
    tuples = []
    for idx in range(D):
        t = []
        tmp = idx
        for _ in range(n):
            t.append(tmp % d)
            tmp //= d
        tuples.append(tuple(t))
    T = [[0] * D for _ in range(D)]
    for i, ain in enumerate(tuples):
        for j, aout in enumerate(tuples):
            prod = K[(ain[0], aout[0])]
            for y in range(1, n):
                prod = mat_mul_Z(prod, K[(ain[y], aout[y])])
            T[i][j] = sum(prod[b][b] for b in range(d))
    P = T
    for _ in range(n - 1):
        P = mat_mul_Z(P, T)
    return sum(P[i][i] for i in range(D)), T


def comb_Z(n, k):
    if k < 0 or k > n:
        return 0
    k = min(k, n - k)
    num = 1
    den = 1
    for i in range(1, k + 1):
        num *= (n - k + i)
        den *= i
    return num // den


def exact_Pn_via_Sn(n):
    """Compute exact integer polynomial P_n(d) via Z[S_n] with Z_n cyclic-orbit compression:
    T_n = d*I + B, B = sum_{S != empty} (-1)^|S| C_S,
    P_n(d) = sum_{k=0}^n C(n, k) sum_{pi in S_n} ([pi] B^k) d^{n - k + cyc(pi)}.
    """
    def cyc_conj(p):
        return tuple((p[(i - 1) % n] + 1) % n for i in range(n))

    def canon_orbit(p):
        best = p
        cur = p
        orb_size = 1
        for _ in range(n - 1):
            cur = cyc_conj(cur)
            if cur == p:
                break
            orb_size += 1
            if cur < best:
                best = cur
        return best, orb_size

    def cyc_perm(perm):
        vis = [False] * n
        c = 0
        for i in range(n):
            if not vis[i]:
                c += 1
                cur = i
                while not vis[cur]:
                    vis[cur] = True
                    cur = perm[cur]
        return c

    B_map = {}
    for mask in range(1, 1 << n):
        sites = [i for i in range(n) if (mask >> i) & 1]
        p = list(range(n))
        k = len(sites)
        for idx in range(k):
            p[sites[idx]] = sites[(idx + 1) % k]
        pt = tuple(p)
        sign = -1 if (k & 1) else 1
        B_map[pt] = B_map.get(pt, 0) + sign
    B_items = [(p, v) for p, v in B_map.items() if v != 0]

    id_p = tuple(range(n))
    Bk_orb = {id_p: (1, 1)}
    canon_cache = {id_p: (id_p, 1)}
    coeffs = {}
    for k in range(n + 1):
        c_nk = comb_Z(n, k)
        for rep, (val, osz) in Bk_orb.items():
            deg = n - k + cyc_perm(rep)
            coeffs[deg] = coeffs.get(deg, 0) + c_nk * val * osz
        if k < n:
            tot = {}
            for r, (v, osz) in Bk_orb.items():
                vosz = v * osz
                for b, vb in B_items:
                    q = tuple(r[b[i]] for i in range(n))
                    res = canon_cache.get(q)
                    if res is None:
                        res = canon_orbit(q)
                        canon_cache[q] = res
                    rep_q = res[0]
                    tot[rep_q] = tot.get(rep_q, 0) + vosz * vb
            Bk_orb = {}
            for rep_q, w in tot.items():
                if w != 0:
                    osz_q = canon_cache[rep_q][1]
                    assert w % osz_q == 0
                    Bk_orb[rep_q] = (w // osz_q, osz_q)
    max_d = max(coeffs)
    return [coeffs.get(i, 0) for i in range(max_d + 1)]


def exact_P9_d3():
    """Exact pure-integer Tr(T_9^9) for d = 3 using S_3 weight blocks and Z_9 cyclic orbits."""
    n = 9
    pow3 = [3 ** i for i in range(10)]

    def rot9(idx):
        return (idx // 3) + (idx % 3) * pow3[8]

    def orbit_info(idx):
        best = idx
        cur = idx
        sz = 1
        for _ in range(8):
            cur = rot9(cur)
            if cur == idx:
                break
            sz += 1
            if cur < best:
                best = cur
        return best, sz

    def single_col_T9(state_int):
        out = {}
        for b0 in range(3):
            dp = {(state_int, b0): 1}
            for y in range(9):
                p3 = pow3[y]
                ndp = {}
                for (st, b_cur), val in dp.items():
                    ap_y = (st // p3) % 3
                    if b_cur != ap_y:
                        key = (st, b_cur)
                        ndp[key] = ndp.get(key, 0) + val
                    else:
                        base = st - ap_y * p3
                        for a_y in range(3):
                            if a_y != ap_y:
                                key = (base + a_y * p3, a_y)
                                ndp[key] = ndp.get(key, 0) - val
                dp = {k: v for k, v in ndp.items() if v != 0}
            for (st, b_end), val in dp.items():
                if b_end == b0:
                    out[st] = out.get(st, 0) + val
        return {k: v for k, v in out.items() if v != 0}

    def weight_mult(c0, c1, c2):
        if c0 == c1 == c2:
            return 1
        if c0 == c1 or c1 == c2:
            return 3
        return 6

    states_by_w = {}
    reps_by_w = {}
    for idx in range(pow3[9]):
        tmp = idx
        c0 = c1 = c2 = 0
        for _ in range(9):
            r = tmp % 3
            if r == 0:
                c0 += 1
            elif r == 1:
                c1 += 1
            else:
                c2 += 1
            tmp //= 3
        if c0 >= c1 >= c2:
            w = (c0, c1, c2)
            states_by_w.setdefault(w, []).append(idx)
            rep, sz = orbit_info(idx)
            if rep == idx:
                reps_by_w.setdefault(w, []).append((rep, sz))

    total_tr9 = 0
    for w, st_list in states_by_w.items():
        mult = weight_mult(*w)
        idx_map = {st: i for i, st in enumerate(st_list)}
        W = len(st_list)
        cols = [None] * W
        rows_T = [[] for _ in range(W)]
        for rep, sz in reps_by_w[w]:
            col_dict = single_col_T9(rep)
            cur_col_st = rep
            cur_items = list(col_dict.items())
            for shift in range(sz):
                ci = idx_map[cur_col_st]
                cols[ci] = [(idx_map[r], v) for r, v in cur_items]
                for r, v in cur_items:
                    rows_T[idx_map[r]].append((ci, v))
                if shift + 1 < sz:
                    cur_col_st = rot9(cur_col_st)
                    cur_items = [(rot9(r), v) for r, v in cur_items]

        def matvec(mat_cols, vec):
            res = [0] * W
            for j, vj in enumerate(vec):
                if vj:
                    for i, aij in mat_cols[j]:
                        res[i] += aij * vj
            return res

        w_tr = 0
        for rep, sz in reps_by_w[w]:
            ri = idx_map[rep]
            v = [0] * W
            v[ri] = 1
            for _ in range(5):
                v = matvec(cols, v)
            u = [0] * W
            u[ri] = 1
            for _ in range(4):
                u = matvec(rows_T, u)
            w_tr += sz * sum(u[i] * v[i] for i in range(W))
        total_tr9 += mult * w_tr
    return total_tr9


def verify_theorem3():
    p2 = exact_loop_poly_coeffs(2)
    p3 = exact_loop_poly_coeffs(3)
    p4 = exact_loop_poly_coeffs(4)

    assert p2 == [0, -4, 7, -4, 1], f"P2 mismatch: {p2}"
    assert p3 == [0, -108, 210, -139, 45, -9, 1], f"P3 mismatch: {p3}"
    assert p4 == [0, -12800, 26424, -18800, 6187, -1152, 156, -16, 1], f"P4 mismatch: {p4}"

    # Cross-check P2, P3, P4 and compute exact P5..P8 via Z[S_n] orbit compression!
    assert exact_Pn_via_Sn(2) == p2
    assert exact_Pn_via_Sn(3) == p3
    assert exact_Pn_via_Sn(4) == p4
    p5 = exact_Pn_via_Sn(5)
    p6 = exact_Pn_via_Sn(6)
    p7 = exact_Pn_via_Sn(7)
    p8 = exact_Pn_via_Sn(8)

    p2_3 = eval_poly_Z(p2, 3)
    p3_3 = eval_poly_Z(p3, 3)
    p4_3 = eval_poly_Z(p4, 3)
    p5_3 = eval_poly_Z(p5, 3)
    p6_3 = eval_poly_Z(p6, 3)
    p6_5 = eval_poly_Z(p6, 5)
    p7_3 = eval_poly_Z(p7, 3)
    p7_4 = eval_poly_Z(p7, 4)
    p8_3 = eval_poly_Z(p8, 3)
    p8_7 = eval_poly_Z(p8, 7)
    t9_3 = exact_P9_d3()

    t2_3, _ = exact_transfer_trace_Z(2, 3)
    t3_3, T3 = exact_transfer_trace_Z(3, 3)
    t4_3, _ = exact_transfer_trace_Z(4, 3)
    t5_3, _ = exact_transfer_trace_Z(5, 3)

    # Entrywise regression check: T_n = d*I + sum_{S != empty} (-1)^|S| C_S
    # where C_S sends |a'_0,...,a'_{n-1}> to the vector with site y_m receiving a'_{y_{m+1}}.
    for n_chk, d_chk in [(3, 3), (4, 2)]:
        _, T_K = exact_transfer_trace_Z(n_chk, d_chk)
        D_chk = d_chk ** n_chk
        tups = []
        for idx in range(D_chk):
            t = []
            tmp = idx
            for _ in range(n_chk):
                t.append(tmp % d_chk)
                tmp //= d_chk
            tups.append(tuple(t))
        tup_to_idx = {t: i for i, t in enumerate(tups)}
        T_alg = [[d_chk if i == j else 0 for j in range(D_chk)] for i in range(D_chk)]
        for mask in range(1, 1 << n_chk):
            sites = [y for y in range(n_chk) if (mask >> y) & 1]
            k_sz = len(sites)
            sgn = -1 if (k_sz & 1) else 1
            for j, ap in enumerate(tups):
                b = list(ap)
                for m in range(k_sz):
                    b[sites[m]] = ap[sites[(m + 1) % k_sz]]
                i = tup_to_idx[tuple(b)]
                T_alg[i][j] += sgn
        assert T_K == T_alg, f"Entrywise T_n != dI + B at n={n_chk}, d={d_chk}!"
    # Explicit non-symmetric matrix elements at n=3, d=3:
    # (0,0,1) -> idx = 9, (0,1,0) -> idx = 3, (1,0,0) -> idx = 1
    assert T3[9][3] == 1 and T3[9][1] == 0
    # (0,1,2) -> idx = 21, (2,0,1) -> idx = 11
    assert T3[21][11] == -1

    # Independent sparse 729x729 exact integer check of Tr(T_6^6) = 2533680
    K6 = {}
    for a in range(3):
        for ap in range(3):
            K6[(a, ap)] = [
                [(1 if (a == ap and b == bp) else 0) - (1 if (a == bp and b == ap) else 0)
                 for bp in range(3)]
                for b in range(3)
            ]
    t3_idx = [(i % 3, (i // 3) % 3, (i // 9) % 3) for i in range(27)]
    H3 = {}
    for i, a3 in enumerate(t3_idx):
        for j, ap3 in enumerate(t3_idx):
            m = mat_mul_Z(mat_mul_Z(K6[(a3[0], ap3[0])], K6[(a3[1], ap3[1])]), K6[(a3[2], ap3[2])])
            if any(m[r][c] != 0 for r in range(3) for c in range(3)):
                H3[(i, j)] = m
    D6 = 729
    T6_sp = [{} for _ in range(D6)]
    for (i0, j0), M0 in H3.items():
        for (i1, j1), M1 in H3.items():
            tr = sum(M0[r][k] * M1[k][r] for r in range(3) for k in range(3))
            if tr != 0:
                T6_sp[i0 + 27 * i1][j0 + 27 * j1] = tr

    def sp_mul_Z(A, B):
        C = [{} for _ in range(D6)]
        for i in range(D6):
            row = {}
            for k, aik in A[i].items():
                for j, bkj in B[k].items():
                    row[j] = row.get(j, 0) + aik * bkj
            C[i] = {j: v for j, v in row.items() if v != 0}
        return C

    T6_2 = sp_mul_Z(T6_sp, T6_sp)
    T6_3 = sp_mul_Z(T6_2, T6_sp)
    t6_3 = 0
    for i in range(D6):
        for k, v1 in T6_3[i].items():
            v2 = T6_3[k].get(i, 0)
            if v2:
                t6_3 += v1 * v2

    assert p2_3 == 24 and t2_3 == 24
    assert p3_3 == 0 and t3_3 == 0
    assert p4_3 == -1680 and t4_3 == -1680
    assert p5_3 == -21264 and t5_3 == -21264
    assert p6_3 == 2533680 and t6_3 == 2533680
    assert p6_5 == -9852936560
    assert p7_3 == 373932096
    assert p7_4 == -78439540608
    assert p8_3 == 5175875808
    assert p8_7 == -4365479508954400704
    assert t9_3 == -73318696624368

    # Exact SU(3) minimal polynomial identity on T3: (T3 - 2I)(T3 + 4I)(T3^2 - T3 + I) == 0
    I27 = [[1 if i == j else 0 for j in range(27)] for i in range(27)]
    A1 = [[T3[i][j] - 2 * I27[i][j] for j in range(27)] for i in range(27)]
    A2 = [[T3[i][j] + 4 * I27[i][j] for j in range(27)] for i in range(27)]
    T3_sq = mat_mul_Z(T3, T3)
    A3 = [[T3_sq[i][j] - T3[i][j] + I27[i][j] for j in range(27)] for i in range(27)]
    minpoly_eval = mat_mul_Z(mat_mul_Z(A1, A2), A3)
    assert all(minpoly_eval[i][j] == 0 for i in range(27) for j in range(27))

    assert sum(T3[i][i] for i in range(27)) == 24
    assert sum(T3_sq[i][i] for i in range(27)) == 48
    T3_cu = mat_mul_Z(T3_sq, T3)
    assert sum(T3_cu[i][i] for i in range(27)) == 0

    return {
        "P2_coeffs": p2,
        "P3_coeffs": p3,
        "P4_coeffs": p4,
        "P5_coeffs": p5,
        "P6_coeffs": p6,
        "P7_coeffs": p7,
        "P8_coeffs": p8,
        "P2_at_3": p2_3,
        "P3_at_3": p3_3,
        "P4_at_3": p4_3,
        "P5_at_3": t5_3,
        "P6_at_3": t6_3,
        "P6_at_5": p6_5,
        "P7_at_3": p7_3,
        "P7_at_4": p7_4,
        "P8_at_3": p8_3,
        "P8_at_7": p8_7,
        "P9_at_3": t9_3,
        "Z2_3_asym": str(Fraction(p2_3, 6 ** 4)),
        "Z3_3_asym": str(Fraction(p3_3, 6 ** 9)),
        "Z4_3_asym": str(Fraction(p4_3, 6 ** 16)),
        "Z5_3_asym": str(Fraction(t5_3, 6 ** 25)),
        "Z6_3_asym": str(Fraction(t6_3, 6 ** 36)),
        "Z6_5_asym": str(Fraction(p6_5, 20 ** 36)),
        "Z7_4_asym": str(Fraction(p7_4, 12 ** 49)),
        "Z8_7_asym": str(Fraction(p8_7, 42 ** 64)),
        "Z9_3_asym": str(Fraction(t9_3, 6 ** 81)),
        "T3_minimal_poly_annihilates_exact": True,
    }


# ---------------------------------------------------------------------------
# Theorem 4: Exact rational verification of Jansma (2026) q=4, n=3 violation
# ---------------------------------------------------------------------------

def verify_jansma_q4_n3():
    """Verify Jansma (arXiv:2612.25622v1) explicit 4-qubit state at n=3:
    |psi> = (4|0000> + 2|1100> + |0110> - |1010> + |0101> + |1001>) / sqrt(24).
    """
    psi = {
        (0, 0, 0, 0): 4,
        (1, 1, 0, 0): 2,
        (0, 1, 1, 0): 1,
        (1, 0, 1, 0): -1,
        (0, 1, 0, 1): 1,
        (1, 0, 0, 1): 1,
    }
    norm_sq = sum(v * v for v in psi.values())
    assert norm_sq == 24

    # 1. Exact merged Z_3^(3)(A:B:CD)
    M_AB = [[0] * 4 for _ in range(4)]
    for (a, b, c, d), v1 in psi.items():
        for (ap, bp, cp, dp), v2 in psi.items():
            if c == cp and d == dp:
                M_AB[a * 2 + b][ap * 2 + bp] += v1 * v2
    K3 = {}
    for a in range(2):
        for ap in range(2):
            K3[(a, ap)] = [[M_AB[a * 2 + b][ap * 2 + bp] for bp in range(2)] for b in range(2)]
    tuples3 = [(i & 1, (i >> 1) & 1, (i >> 2) & 1) for i in range(8)]
    T_merged = [[0] * 8 for _ in range(8)]
    for i, at in enumerate(tuples3):
        for j, atp in enumerate(tuples3):
            prod = mat_mul_Z(mat_mul_Z(K3[(at[0], atp[0])], K3[(at[1], atp[1])]), K3[(at[2], atp[2])])
            T_merged[i][j] = prod[0][0] + prod[1][1]
    T_m3 = mat_mul_Z(mat_mul_Z(T_merged, T_merged), T_merged)
    M3_num = sum(T_m3[i][i] for i in range(8))
    Z3_3 = Fraction(M3_num, 24 ** 9)

    # 2. Exact fine Z_3^(4)(A:B:C:D) via exact 512x512 sparse integer slice transfer matrix
    S = {}
    for c in range(2):
        for cp in range(2):
            mat = [[0] * 4 for _ in range(4)]
            for a in range(2):
                for b in range(2):
                    for ap in range(2):
                        for bp in range(2):
                            val = 0
                            for d in range(2):
                                val += psi.get((a, b, c, d), 0) * psi.get((ap, bp, cp, d), 0)
                            mat[a * 2 + b][ap * 2 + bp] = val
            S[(c, cp)] = mat

    M_row = {}
    for cr in range(8):
        c_bits = (cr & 1, (cr >> 1) & 1, (cr >> 2) & 1)
        for cpr in range(8):
            cp_bits = (cpr & 1, (cpr >> 1) & 1, (cpr >> 2) & 1)
            mat = [[0] * 8 for _ in range(8)]
            for ar in range(8):
                a_bits = (ar & 1, (ar >> 1) & 1, (ar >> 2) & 1)
                for an in range(8):
                    an_bits = (an & 1, (an >> 1) & 1, (an >> 2) & 1)
                    p = [[1, 0], [0, 1]]
                    for y in range(3):
                        Sy = S[(c_bits[y], cp_bits[y])]
                        ay = a_bits[y]
                        any_ = an_bits[y]
                        By = [[Sy[ay * 2 + b][any_ * 2 + bp] for bp in range(2)] for b in range(2)]
                        p = [
                            [p[0][0] * By[0][0] + p[0][1] * By[1][0], p[0][0] * By[0][1] + p[0][1] * By[1][1]],
                            [p[1][0] * By[0][0] + p[1][1] * By[1][0], p[1][0] * By[0][1] + p[1][1] * By[1][1]],
                        ]
                    mat[ar][an] = p[0][0] + p[1][1]
            M_row[(cr, cpr)] = mat

    nz_pairs = [
        (cr, cpr) for cr in range(8) for cpr in range(8)
        if any(M_row[(cr, cpr)][i][j] != 0 for i in range(8) for j in range(8))
    ]

    W_sparse = [{} for _ in range(512)]
    for c0, cp0 in nz_pairs:
        M0 = M_row[(c0, cp0)]
        for c1, cp1 in nz_pairs:
            M01 = mat_mul_Z(M0, M_row[(c1, cp1)])
            if not any(M01[i][j] != 0 for i in range(8) for j in range(8)):
                continue
            for c2, cp2 in nz_pairs:
                M2 = M_row[(c2, cp2)]
                tr = 0
                for i in range(8):
                    row01 = M01[i]
                    for k in range(8):
                        v = row01[k]
                        if v:
                            tr += v * M2[k][i]
                if tr != 0:
                    cin = c0 + (c1 << 3) + (c2 << 6)
                    cout = cp0 + (cp1 << 3) + (cp2 << 6)
                    W_sparse[cin][cout] = tr

    F3_num = 0
    for i in range(512):
        Wi = W_sparse[i]
        if not Wi:
            continue
        row2 = {}
        for k, wik in Wi.items():
            for j, wkj in W_sparse[k].items():
                row2[j] = row2.get(j, 0) + wik * wkj
        for j, w2ij in row2.items():
            wji = W_sparse[j].get(i, 0)
            if wji:
                F3_num += w2ij * wji

    Z3_4 = Fraction(F3_num, 24 ** 27)
    diff_num = F3_num - (M3_num ** 3)
    assert diff_num > 0, f"Expected Jansma violation F3_num > M3_num^3, got diff={diff_num}"

    return {
        "M3_unnormalized_int": M3_num,
        "F3_unnormalized_int": F3_num,
        "F3_minus_M3_cubed_int": diff_num,
        "Z3_3_exact": str(Z3_3),
        "Z3_4_exact": str(Z3_4),
        "ratio_Z3_4_over_Z3_3_cubed": str(Fraction(F3_num, M3_num ** 3)),
        "violation_certified_exact": (F3_num > M3_num ** 3),
    }


def main():
    ast_tuple = assert_ast_zero_float(__file__)
    print(f"[AST] Zero-float audit PASSED: AST={ast_tuple}")

    t1 = verify_theorem1()
    print("[Theorem 1] Exact rational M_cut = L^T L, PSD, deficit & |C_4> PASSED")

    t2 = verify_theorem2()
    print("[Theorem 2] Exact rational Z_n^(3) = Tr((Lambda W)^n), I - W^T W >= 0, saturation PASSED")

    t3 = verify_theorem3()
    print(f"[Theorem 3] Exact P_2..P_8 & Tr(T_5^5)={t3['P5_at_3']}, P_8(7)={t3['P8_at_7']}, P_9(3)={t3['P9_at_3']} PASSED")

    t4 = verify_jansma_q4_n3()
    print("[Theorem 4] Exact rational Jansma (q=4, n=3) violation F3 > M3^3 PASSED")

    cert = {
        "ast_zero_float": list(ast_tuple),
        "theorem1_renyi2_monotone": t1,
        "theorem2_contraction_and_saturation": t2,
        "theorem3_nonpositivity_antisymmetric": t3,
        "theorem4_jansma_q4_n3_violation": t4,
    }
    out_dir = os.path.join(os.path.dirname(os.path.dirname(os.path.abspath(__file__))), "certs")
    os.makedirs(out_dir, exist_ok=True)
    out_path = os.path.join(out_dir, "zero_float_certificate.json")
    with open(out_path, "w", encoding="utf-8") as f:
        json.dump(cert, f, indent=2)
    print(f"[CERT] Written to {out_path}")


if __name__ == "__main__":
    main()
