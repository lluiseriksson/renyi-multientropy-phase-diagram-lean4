# Complete Monotonicity Phase Diagram of Rényi Multi-Entropy

**Author:** Lluis Eriksson (Independent Researcher, Östersund, Sweden)  
**License:** MIT (code and Lean 4 formalization) / CC-BY-4.0 (manuscript)

Companion verification repository for the monograph:
> *Complete Monotonicity Phase Diagram of Rényi Multi-Entropy: Arbitrary-Party Rényi-2 Positivity, Universal Single-Party Saturation, and Antisymmetric Non-Positivity*

## Summary of Results

This monograph resolves every remaining open monotonicity regime of the $q$-party $n$-th Rényi multi-entropy coarse-graining conjecture of Gadde, Jain, Krishna, Kulkarni, and Sharma (*JHEP* 02 (2024) 025) across all integers $q \ge 2$ and $n \ge 2$:

1. **Arbitrary-Party Rényi-2 Monotonicity (`n = 2`, all `q >= 3`, Theorem 3.1):** A codimension-2 replica-boundary Gram realignment $M_{\mathrm{cut}} = L^\dagger L \succeq 0$ proves $Z_2^{(q)} \le (Z_2^{(q-1)})^2$ ($\psi\mathrm{CG}$, $\rho\mathrm{CG}$, $\rho\mathrm{PT}$ across the entire partition lattice $\Pi(q)$), exact deficit $0 \le S_2^{(q)} - S_2^{(q-1)} = 2^{2-q} S_2(\sigma_{\mathrm{cut}}) \le \log r$, and exact lower/upper endpoint characterizations, together with the exact $q = 4$ linear cluster-state cut spectrum $\{1/32, 1/32\}$ separating $I(C:D) = 0$ from saturation.
2. **Exact Tripartite Rényi-2 Divisibility Obstruction (Proposition 3.2):** For $q = 3$ and prescribed local ranks $(r_2, r_3)$ with $r = \min(r_2, r_3) \le s = \max(r_2, r_3)$, upper-bound attainment $\Delta S_2 = \log r$ holds if and only if $r \mid s$ and $d_1 \ge s/r$.
3. **Universal Single-Party Contraction & Complete-Factorization Saturation (all `q >= 3, n >= 2`, Theorem 4.1):** Schmidt slicing gives $Z_n^{(q)} = \operatorname{Tr}((\Lambda W)^n)$ with $\|W\|_{\mathrm{op}} \le 1$, proving $|Z_n^{(q)}| \le (\operatorname{Tr}\rho_{A_k}^n)^{n^{q-2}}$ with equality iff $\rho_{A_{\setminus k}} = \bigotimes_{j \ne k} \rho_{A_j}$ (so global single-party coarse-graining survives inside Jansma's $(q \ge 4, n \ge 3)$ failure quadrant).
4. **$SU(3) \times \mathbb{Z}_3$ Mechanism & All-$q$ Non-Positivity for `3 <= n <= 9` (Theorem 5.1 & Corollary 5.2):** Exact $SU(3) \times \mathbb{Z}_3$ diagonalization of $T_3$, entrywise group-algebra expansion $T_n = dI + B \in \mathbb{Z}[S_n]$, exact integer witnesses $P_4(3)=-1680$, $P_5(3)=-21264$, $P_6(5)=-9\,852\,936\,560$, $P_7(4)=-78\,439\,540\,608$, $P_8(7)=-4\,365\,479\,508\,954\,400\,704$, $P_9(3)=-73\,318\,696\,624\,368$, and all-$q \ge 3$ refutation of universal strict positivity across $3 \le n \le 9$.
5. **Complete Phase Diagram & Exact Rational Jansma Check (Theorem 6.1 & Example 6.2):** Full classification across $\mathbb{Z}_{\ge 2}^2$ with exact integer verification of Jansma's $(q=4, n=3)$ violation ($F_3 - M_3^3 > 0$).

## Repository Structure & Honest Scope

| Layer | Path | Scope |
|---|---|---|
| Manuscript | `paper/main.tex`, `paper/main.pdf` | Complete analytical proofs for arbitrary finite-dimensional complex Hilbert spaces (except computer-assisted integer witness evaluations $P_4$--$P_9$ and Example 6.2) |
| Zero-Float Verifier | `scripts/verify_zero_float.py`, `certs/zero_float_certificate.json` | Audited at `AST=(0,0,0,0)` (zero floats, zero float imports, zero `/` division): exact rational $M_{\mathrm{cut}} = L^T L$, $LDL^T$, entrywise $T_n = dI + B$, exact $P_2$--$P_8$ & $P_9(3)$, Jansma $(q=4, n=3)$ exact ratio |
| Adversarial Test Suite | `tests/test_adversarial.py` | `pytest -W error` (12 tests): complex Haar-random checks at $q = 4, 5$ ($n = 2$) and $q = 3$ ($n = 2, 3, 4$), labeled $SU(3) \times \mathbb{Z}_3$ octet eigenvectors, 15 seeded local perturbations around $|\psi_{\mathrm{asym}}\rangle$ |
| Lean 4.36.0 Formalization | `lean/MultiEntropy/*.lean`, `lean/AuditAxioms.lean` | Pure-`Init` Lean `4.36.0` (`lake build --wfail`, `0 sorry`, `0 Classical.choice`, `0 native_decide`, 47/47 public theorems axiom-audited): finite integer-list inequalities, $P_2, P_3$ factorizations, Eisenstein $\mathbb{Z}[\zeta]$ trace cancellation, divisibility arithmetic, odd-power sign preservation, 3-way phase/positivity range partition |

## Reproducing All Checks

```bash
# 1. Zero-float exact integer/rational verification
python3 scripts/verify_zero_float.py

# 2. Adversarial pytest suite (requires numpy, pytest)
pytest -q -W error tests/test_adversarial.py

# 3. Pure-Init Lean 4.36.0 build + 47/47 axiom audit
cd lean
lake build --wfail
lake env lean AuditAxioms.lean
```
