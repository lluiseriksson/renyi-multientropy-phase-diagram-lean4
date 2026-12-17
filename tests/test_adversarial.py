"""Adversarial test suite for:
Complete Phase Diagram of the Renyi Multi-Entropy Monotonicity Conjecture.

Run with: pytest -W error tests/test_adversarial.py
"""

import json
import os
import sys
import numpy as np
import pytest

ROOT = os.path.dirname(os.path.dirname(os.path.abspath(__file__)))
sys.path.insert(0, os.path.join(ROOT, "scripts"))
import verify_zero_float as vzf  # noqa: E402


# ---------------------------------------------------------------------------
# 1. Zero-float AST & certificate integrity
# ---------------------------------------------------------------------------

def test_zero_float_ast_and_certificate():
    script_path = os.path.join(ROOT, "scripts", "verify_zero_float.py")
    assert vzf.assert_ast_zero_float(script_path) == (0, 0, 0, 0)
    cert_path = os.path.join(ROOT, "certs", "zero_float_certificate.json")
    assert os.path.exists(cert_path)
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    assert cert["ast_zero_float"] == [0, 0, 0, 0]
    assert cert["theorem1_renyi2_monotone"]["q3_divisibility_r2_s6"]["ratio_Z2_3_over_Z2_2_sq"] == "1/4"
    assert cert["theorem3_nonpositivity_antisymmetric"]["P2_at_3"] == 24
    assert cert["theorem3_nonpositivity_antisymmetric"]["P3_at_3"] == 0
    assert cert["theorem3_nonpositivity_antisymmetric"]["P4_at_3"] == -1680
    assert cert["theorem3_nonpositivity_antisymmetric"]["P5_at_3"] == -21264
    assert cert["theorem3_nonpositivity_antisymmetric"]["P6_at_3"] == 2533680
    assert cert["theorem3_nonpositivity_antisymmetric"]["P6_at_5"] == -9852936560
    assert cert["theorem3_nonpositivity_antisymmetric"]["P7_at_4"] == -78439540608
    assert cert["theorem3_nonpositivity_antisymmetric"]["P8_at_7"] == -4365479508954400704
    assert cert["theorem3_nonpositivity_antisymmetric"]["P9_at_3"] == -73318696624368
    assert len(cert["theorem3_nonpositivity_antisymmetric"]["P7_coeffs"]) == 15
    assert cert["theorem4_jansma_q4_n3_violation"]["violation_certified_exact"] is True


# ---------------------------------------------------------------------------
# 2. Theorem 1: Random complex Haar states (q=3, 4, 5) at n=2
# ---------------------------------------------------------------------------

def _haar_state(rng, shape):
    psi = rng.normal(size=shape) + 1j * rng.normal(size=shape)
    return psi / np.linalg.norm(psi)


def test_theorem1_q4_complex_haar():
    rng = np.random.default_rng(20261217)
    for dims in [(2, 2, 2, 2), (2, 3, 2, 2), (2, 2, 3, 2)]:
        dA, dB, dC, dD = dims
        for _ in range(5):
            psi = _haar_state(rng, dims)
            # Contract B within each copy: T[a, ap, c, cp, d, dp]
            T = np.einsum("abcd,ebfg->aecfdg", psi, psi.conj())
            # Face-0 tensor L: contract A across x1=0,1
            # L[c0, c0p, c1, c1p, d0, d0p, d1, d1p]
            L = np.einsum("aecfdg,eahijk->cfhidgjk", T, T)
            # Verify ket-bra conjugation symmetry: conj(L(c0,c0p,c1,c1p; d0,d0p,d1,d1p)) = L(c0p,c0,c1p,c1; d0p,d0,d1p,d1)
            L_swapped = L.transpose(1, 0, 3, 2, 5, 4, 7, 6)
            assert np.allclose(L.conj(), L_swapped, rtol=1e-12, atol=1e-12)

            L_mat = L.reshape(dC ** 4, dD ** 4)
            M_cut = L_mat.conj().T @ L_mat
            evals = np.linalg.eigvalsh(M_cut)
            assert np.min(evals) >= -1e-13
            Z2_3_from_M = np.trace(M_cut).real
            Z2_4_from_M = np.trace(M_cut @ M_cut).real

            # Independent direct Z_2^(3)(A:B:CD)
            psi3 = psi.reshape(dA, dB, dC * dD)
            T3 = np.einsum("abe,fbg->afeg", psi3, psi3.conj())
            R3 = np.einsum("afeg,fahk->eghk", T3, T3)
            R3_mat = R3.transpose(0, 2, 1, 3).reshape((dC * dD) ** 2, (dC * dD) ** 2)
            Z2_3_direct = np.trace(R3_mat @ R3_mat).real

            assert np.isclose(Z2_3_from_M, Z2_3_direct, rtol=1e-12, atol=1e-13)
            assert Z2_4_from_M > 0
            assert Z2_4_from_M <= Z2_3_from_M ** 2 + 1e-14

            # Check sharp two-sided deficit sandwich
            S2_3 = -0.5 * np.log(Z2_3_from_M)
            S2_4 = -0.25 * np.log(Z2_4_from_M)
            sigma = M_cut / Z2_3_from_M
            S2_sigma = -np.log(np.trace(sigma @ sigma).real)
            assert np.isclose(S2_4 - S2_3, 0.25 * S2_sigma, rtol=1e-12, atol=1e-12)
            assert -1e-12 <= S2_4 - S2_3 <= np.log(min(dC, dD)) + 1e-12


def test_theorem1_q5_complex_haar():
    """Verify face-0 conjugation symmetry, M_cut PSD, and direct H_slice match on 5-qubit complex states."""
    rng = np.random.default_rng(555)
    psi = _haar_state(rng, (2, 2, 2, 2, 2))
    # Parties (A, B, C, D, E), B unshifted, merge (D, E).
    T = np.einsum("abcde,fbgij->afcgdiej", psi, psi.conj())
    P = np.einsum("afcgdiej,fakhblmn->cgkhdiblejmn", T, T)
    P_flat = P.reshape(2, 2, 2, 2, 16, 16)
    L_t = np.einsum("abcdDE,badcFG->DFEG", P_flat, P_flat)
    L = L_t.reshape(256, 256)
    M_cut = L.conj().T @ L
    evals = np.linalg.eigvalsh(M_cut)
    assert np.min(evals) >= -1e-13
    Z2_4 = np.trace(M_cut).real
    Z2_5 = np.trace(M_cut @ M_cut).real
    assert Z2_5 > 0
    assert Z2_5 <= Z2_4 ** 2 + 1e-14

    # Independent direct check of Z_2^(5) via codimension-1 H_slice (without M_cut = L^\dagger L):
    # Contract D between face x4=0 and face x4=1 directly into H_slice[(E_ket0..7), (E_bra0..7)]!
    L_full = L_t.reshape(2, 2, 2, 2, 2, 2, 2, 2, 16, 16)  # d0,d0p,d1,d1p,d2,d2p,d3,d3p, E01, E23
    L_sw = L_full.transpose(1, 0, 3, 2, 5, 4, 7, 6, 8, 9).reshape(256, 256)
    H_slice = L.T @ L_sw  # H_slice[(e0,e0p,e1,e1p,e2,e2p,e3,e3p), (e4,e4p,e5,e5p,e6,e6p,e7,e7p)] reshaped
    Z2_5_direct = np.sum(np.abs(H_slice) ** 2).real
    assert np.isclose(Z2_5, Z2_5_direct, rtol=1e-11, atol=1e-12)

    # Independent check of Z2_4(A:B:C:DE):
    psi4 = psi.reshape(2, 2, 2, 4)
    T4 = np.einsum("abcd,ebfg->aecfdg", psi4, psi4.conj())
    L4 = np.einsum("aecfdg,eahijk->cfhidgjk", T4, T4).reshape(16, 256)
    Z2_4_direct = np.trace((L4.conj().T @ L4) @ (L4.conj().T @ L4)).real
    assert np.isclose(Z2_4, Z2_4_direct, rtol=1e-11, atol=1e-12)


# ---------------------------------------------------------------------------
# 3. Theorem 2: Contraction identity Z_n^(3) = Tr((Lambda W)^n) & Saturation
# ---------------------------------------------------------------------------

def _Z_n_tripartite_direct(psi, n):
    dA, dB, dC = psi.shape
    rho_BC = np.einsum("abc,ade->bcde", psi, psi.conj())
    K = rho_BC.transpose(0, 2, 1, 3)  # K[b, bp, c, cp]
    # Build T_n of size dB^n x dB^n
    D = dB ** n
    T = np.zeros((D, D), dtype=np.complex128)
    tuples = [np.unravel_index(i, (dB,) * n) for i in range(D)]
    for i, bt in enumerate(tuples):
        for j, btp in enumerate(tuples):
            prod = K[bt[0], btp[0]]
            for y in range(1, n):
                prod = prod @ K[bt[y], btp[y]]
            T[i, j] = np.trace(prod)
    P = np.linalg.matrix_power(T, n)
    return np.trace(P)


def _Z_n_tripartite_contraction(psi, n):
    dA, dB, dC = psi.shape
    Psi = psi.reshape(dA, dB * dC)
    U, s, Vh = np.linalg.svd(Psi, full_matrices=False)
    mask = s > 1e-12
    lam = (s[mask] ** 2)
    V = Vh[mask, :].T  # shape (dB*dC, rA), columns are exact Schmidt vectors |v_k>, V^dagger V = I
    rA = len(lam)
    assert np.allclose(V.conj().T @ V, np.eye(rA), rtol=1e-12, atol=1e-12)
    V_t = V.reshape(dB, dC, rA)
    # G[i, j][c, cp] = sum_b conj(V[b, c, i]) * V[b, cp, j]
    G = np.einsum("bci,bdj->ijcd", V_t.conj(), V_t)
    D = rA ** n
    tuples = [np.unravel_index(idx, (rA,) * n) for idx in range(D)]
    W = np.zeros((D, D), dtype=np.complex128)
    for i, it in enumerate(tuples):
        for j, jt in enumerate(tuples):
            prod = G[it[0], jt[0]]
            for y in range(1, n):
                prod = prod @ G[it[y], jt[y]]
            W[i, j] = np.trace(prod)
    op_norm_W = np.linalg.norm(W, ord=2)
    lam_vec = np.array([np.prod([lam[a] for a in it]) for it in tuples])
    LW = lam_vec[:, None] * W
    Zn = np.trace(np.linalg.matrix_power(LW, n))
    bound = (np.sum(lam ** n)) ** n
    return Zn, op_norm_W, bound


@pytest.mark.parametrize("n", [2, 3, 4])
def test_theorem2_tripartite_complex_haar(n):
    rng = np.random.default_rng(1000 + n)
    for _ in range(4):
        psi = _haar_state(rng, (2, 2, 2))
        z_dir = _Z_n_tripartite_direct(psi, n)
        z_con, norm_W, bound = _Z_n_tripartite_contraction(psi, n)
        assert abs(z_dir.imag) < 1e-12
        assert abs(z_con.imag) < 1e-12
        assert np.isclose(z_dir.real, z_con.real, rtol=1e-11, atol=1e-13)
        assert norm_W <= 1.0 + 1e-12
        assert abs(z_con.real) <= bound + 1e-13


@pytest.mark.parametrize("n", [2, 3, 4])
def test_theorem2_star_saturation_iff_zero_mutual_info(n):
    rng = np.random.default_rng(2000 + n)
    # Build random bipartite states |phi1>_{A1 B} and |phi2>_{A2 C} -> I(B:C) = 0
    phi1 = _haar_state(rng, (2, 2))
    phi2 = _haar_state(rng, (2, 2))
    psi_star = np.einsum("ab,cd->acbd", phi1, phi2).reshape(4, 2, 2)
    # Apply random unitary on A (C^4)
    X = rng.normal(size=(4, 4)) + 1j * rng.normal(size=(4, 4))
    Q, _ = np.linalg.qr(X)
    psi_star = np.einsum("xa,abc->xbc", Q, psi_star)

    z_dir = _Z_n_tripartite_direct(psi_star, n)
    z_con, norm_W, bound = _Z_n_tripartite_contraction(psi_star, n)
    assert np.isclose(z_dir.real, bound, rtol=1e-11, atol=1e-12)
    assert np.isclose(z_con.real, bound, rtol=1e-11, atol=1e-12)
    assert np.isclose(norm_W, 1.0, rtol=1e-12, atol=1e-12)


def test_theorem3_local_perturbations_around_antisymmetric():
    """Deterministic local complex perturbations around |psi_asym> remain non-negative at n=3."""
    eps = np.zeros((3, 3, 3), dtype=np.complex128)
    for i in range(3):
        for j in range(3):
            for k in range(3):
                if len({i, j, k}) == 3:
                    inv = (i > j) + (i > k) + (j > k)
                    eps[i, j, k] = ((-1) ** inv) / np.sqrt(6.0)
    z0 = _Z_n_tripartite_direct(eps, 3)
    assert abs(z0) < 1e-13
    rng = np.random.default_rng(777)
    for scale in [1e-3, 1e-2, 5e-2]:
        for _ in range(5):
            pert = rng.normal(size=(3, 3, 3)) + 1j * rng.normal(size=(3, 3, 3))
            psi_p = eps + scale * pert
            psi_p /= np.linalg.norm(psi_p)
            zp = _Z_n_tripartite_direct(psi_p, 3)
            assert abs(zp.imag) < 1e-12
            assert zp.real >= -1e-13


# ---------------------------------------------------------------------------
# 4. Theorem 3: SU(3) transfer-matrix symmetry, loop polynomials & odd-q signs
# ---------------------------------------------------------------------------

def test_theorem3_su3_symmetry_and_polynomials():
    # Verify exact factorizations of P2, P3 across d=1..8
    p2 = vzf.exact_loop_poly_coeffs(2)
    p3 = vzf.exact_loop_poly_coeffs(3)
    for d in range(1, 9):
        assert vzf.eval_poly_Z(p2, d) == d * (d - 1) * (d * d - 3 * d + 4)
        assert vzf.eval_poly_Z(p3, d) == d * (d - 1) * (d - 3) * (d ** 3 - 5 * d * d + 22 * d - 36)

    # Verify T3 commutes with U^{\otimes 3} for random Haar U in SU(3)
    _, T3_int = vzf.exact_transfer_trace_Z(3, 3)
    T3 = np.array(T3_int, dtype=np.complex128)
    rng = np.random.default_rng(333)
    X = rng.normal(size=(3, 3)) + 1j * rng.normal(size=(3, 3))
    U, _ = np.linalg.qr(X)
    U /= np.linalg.det(U) ** (1.0 / 3.0)
    U3 = np.kron(np.kron(U, U), U)
    assert np.allclose(T3 @ U3, U3 @ T3, rtol=1e-12, atol=1e-12)

    # Verify exact eigenvalues of T3 match SU(3) irreps: 2 (x10), -4 (x1), e^{\pm i pi/3} (x8 each)
    evals = np.linalg.eigvals(T3)
    c2 = np.sum(np.isclose(evals, 2.0, rtol=1e-11, atol=1e-11))
    cm4 = np.sum(np.isclose(evals, -4.0, rtol=1e-11, atol=1e-11))
    cp = np.sum(np.isclose(evals, 0.5 + 1j * np.sqrt(3) / 2, rtol=1e-11, atol=1e-11))
    cm = np.sum(np.isclose(evals, 0.5 - 1j * np.sqrt(3) / 2, rtol=1e-11, atol=1e-11))
    assert (c2, cm4, cp, cm) == (10, 1, 8, 8)
    assert abs(np.trace(T3 @ T3 @ T3)) < 1e-10

    # Entrywise orientation check: verify T3 = 3*I + B and labeled octet eigenvectors
    # C|a0,a1,a2> = |a1,a2,a0> (site m receives a_{m+1}), index = a0 + 3*a1 + 9*a2
    C_shift = np.zeros((27, 27), dtype=np.complex128)
    for a0 in range(3):
        for a1 in range(3):
            for a2 in range(3):
                j = a0 + 3 * a1 + 9 * a2
                i = a1 + 3 * a2 + 9 * a0
                C_shift[i, j] = 1.0
    omega = np.exp(2j * np.pi / 3.0)
    idx_001, idx_010, idx_100 = 9, 3, 1
    assert T3_int[idx_001][idx_010] == 1 and T3_int[idx_001][idx_100] == 0
    v_plus = np.zeros(27, dtype=np.complex128)
    v_plus[idx_001] = 1.0
    v_plus[idx_010] = omega ** (-1)
    v_plus[idx_100] = omega ** (-2)
    v_minus = np.zeros(27, dtype=np.complex128)
    v_minus[idx_001] = 1.0
    v_minus[idx_010] = omega
    v_minus[idx_100] = omega ** 2
    assert np.allclose(C_shift @ v_plus, omega * v_plus, rtol=1e-12, atol=1e-12)
    assert np.allclose(C_shift @ v_minus, (omega ** (-1)) * v_minus, rtol=1e-12, atol=1e-12)
    assert np.allclose(T3 @ v_plus, np.exp(-1j * np.pi / 3.0) * v_plus, rtol=1e-12, atol=1e-12)
    assert np.allclose(T3 @ v_minus, np.exp(1j * np.pi / 3.0) * v_minus, rtol=1e-12, atol=1e-12)


# ---------------------------------------------------------------------------
# 5. Theorem 4: Jansma (2026) numerical violation magnitude cross-check
# ---------------------------------------------------------------------------

def test_theorem4_jansma_violation_magnitude():
    cert_path = os.path.join(ROOT, "certs", "zero_float_certificate.json")
    with open(cert_path, "r", encoding="utf-8") as f:
        cert = json.load(f)
    j = cert["theorem4_jansma_q4_n3_violation"]
    M3 = j["M3_unnormalized_int"]
    F3 = j["F3_unnormalized_int"]
    assert F3 > M3 ** 3
    delta_S3 = (1.0 / 18.0) * np.log(F3 / (M3 ** 3))
    # Matches Jansma (arXiv:2612.25622v1, eq. 29): S_3^(3) - S_3^(4) \approx 8.2e-4
    assert 8.20e-4 < delta_S3 < 8.23e-4
