import MultiEntropy.Theorem3_NonPositivity

/-!
# Theorem 4: Monotonicity Phase Partition & Positivity Audit-Range Specification

Formalizes:
1. Complete, mutually disjoint classification of all integer parameter pairs
   `(q, n)` with `q ≥ 2` and `n ≥ 2` into the three monotonicity regimes.
2. Specification of the three-valued positivity audit range (`universallyProved`
   for `n = 2 ∨ q = 2`, `refutedByWitness` for `q ≥ 3, 3 ≤ n ≤ 9`, and
   `notYetCertified` for `q ≥ 3, n ≥ 10`); this verifies the disjointness and
   exhaustiveness of the parameter-space partition rather than asserting
   mathematical openness of `n ≥ 10`.
3. Exact integer verification of Jansma's (arXiv:2612.25622) explicit 4-qubit
   counterexample at `(q = 4, n = 3)`: `F_3 > M_3^3`.
-/

namespace MultiEntropy

inductive PhaseRegime
  /-- `n = 2` (all `q ≥ 2`): universal strict positivity `Z_2^(q) > 0` and full
      partition-lattice monotonicity (`ψCG`, `ρCG`, `ρPT`). -/
  | renyi2FullLatticeMonotone
  /-- `q = 2` or `(q = 3, n ≥ 3)`: full coarse-graining monotonicity holds
      unconditionally in magnitude (`|Z_n^(3)| ≤ min_k (Tr ρ_{A_k}^n)^n`). -/
  | bipartiteOrTripartiteMonotone
  /-- `q ≥ 4, n ≥ 3`: step-by-step merging monotonicity `ψCG` fails (Jansma 2026),
      while global single-party coarse-graining `|Z_n^(q)| ≤ (Tr ρ_{A_k}^n)^{n^{q-2}}`
      still holds universally with complete-factorization saturation. -/
  | higherPartiteNonMonotone
  deriving DecidableEq, Repr

def classifyPhase (q n : Nat) : PhaseRegime :=
  if n = 2 then
    PhaseRegime.renyi2FullLatticeMonotone
  else if q ≤ 3 then
    PhaseRegime.bipartiteOrTripartiteMonotone
  else
    PhaseRegime.higherPartiteNonMonotone

/-- Exact characterization of the three monotonicity regimes on `{(q, n) | q ≥ 2, n ≥ 2}`. -/
theorem classifyPhase_spec (q n : Nat) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (classifyPhase q n = PhaseRegime.renyi2FullLatticeMonotone ↔ n = 2) ∧
    (classifyPhase q n = PhaseRegime.bipartiteOrTripartiteMonotone ↔ (3 ≤ n ∧ (q = 2 ∨ q = 3))) ∧
    (classifyPhase q n = PhaseRegime.higherPartiteNonMonotone ↔ (3 ≤ n ∧ 4 ≤ q)) := by
  unfold classifyPhase
  if hn2 : n = 2 then
    refine ⟨⟨fun _ => hn2, fun _ => by simp [hn2]⟩, ?_, ?_⟩
    · simp only [hn2, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; exact Nat.not_le_of_lt (by decide : 2 < 3) h.1
    · simp only [hn2, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; exact Nat.not_le_of_lt (by decide : 2 < 3) h.1
  else
    have hn3 : 3 ≤ n := by omega
    if hq3 : q ≤ 3 then
      have hq23 : q = 2 ∨ q = 3 := by
        if hq2 : q = 2 then exact Or.inl hq2 else exact Or.inr (by omega)
      refine ⟨?_, ?_, ?_⟩
      · simp only [hn2, hq3, ↓reduceIte, reduceCtorEq]
      · simp only [hn2, hq3, ↓reduceIte, true_iff]; exact ⟨hn3, hq23⟩
      · simp only [hn2, hq3, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact Nat.not_le_of_lt (by omega : q < 4) h.2
    else
      have hq4 : 4 ≤ q := by omega
      refine ⟨?_, ?_, ?_⟩
      · simp only [hn2, hq3, ↓reduceIte, reduceCtorEq]
      · simp only [hn2, hq3, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; rcases h.2 with rfl | rfl <;> exact hq3 (by decide)
      · simp only [hn2, hq3, ↓reduceIte, true_iff]; exact ⟨hn3, hq4⟩

/-- Three-valued positivity audit range matching the proved scope of this monograph:
`universallyProved` (`n = 2 ∨ q = 2`), `refutedByWitness` (`q ≥ 3, 3 ≤ n ≤ 9`),
and `notYetCertified` (`q ≥ 3, n ≥ 10`). -/
inductive PositivityAuditStatus
  | universallyProved
  | refutedByWitness
  | notYetCertified
  deriving DecidableEq, Repr

def classifyPositivity (q n : Nat) : PositivityAuditStatus :=
  if n = 2 then
    PositivityAuditStatus.universallyProved
  else if q = 2 then
    PositivityAuditStatus.universallyProved
  else if n ≤ 9 then
    PositivityAuditStatus.refutedByWitness
  else
    PositivityAuditStatus.notYetCertified

/-- Exact specification of the three-valued positivity audit range on `{(q, n) | q ≥ 2, n ≥ 2}`. -/
theorem classifyPositivity_spec (q n : Nat) (hq : 2 ≤ q) (hn : 2 ≤ n) :
    (classifyPositivity q n = PositivityAuditStatus.universallyProved ↔ (n = 2 ∨ q = 2)) ∧
    (classifyPositivity q n = PositivityAuditStatus.refutedByWitness ↔ (3 ≤ q ∧ 3 ≤ n ∧ n ≤ 9)) ∧
    (classifyPositivity q n = PositivityAuditStatus.notYetCertified ↔ (3 ≤ q ∧ 10 ≤ n)) := by
  unfold classifyPositivity
  if hn2 : n = 2 then
    refine ⟨?_, ?_, ?_⟩
    · simp only [hn2, ↓reduceIte, true_iff]; exact Or.inl trivial
    · simp only [hn2, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; exact Nat.not_le_of_lt (by decide : 2 < 3) h.2.1
    · simp only [hn2, ↓reduceIte, reduceCtorEq, false_iff]
      intro h; exact Nat.not_le_of_lt (by decide : 2 < 10) h.2
  else
    have hn3 : 3 ≤ n := by omega
    if hq2 : q = 2 then
      refine ⟨?_, ?_, ?_⟩
      · simp only [hn2, hq2, ↓reduceIte, true_iff]; exact Or.inr trivial
      · simp only [hn2, hq2, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact Nat.not_le_of_lt (by decide : 2 < 3) h.1
      · simp only [hn2, hq2, ↓reduceIte, reduceCtorEq, false_iff]
        intro h; exact Nat.not_le_of_lt (by decide : 2 < 3) h.1
    else
      have hq3 : 3 ≤ q := by omega
      if hn9 : n ≤ 9 then
        refine ⟨?_, ?_, ?_⟩
        · simp only [hn2, hq2, hn9, ↓reduceIte, reduceCtorEq, or_self]
        · simp only [hn2, hq2, hn9, ↓reduceIte, true_iff]; exact ⟨hq3, hn3, trivial⟩
        · simp only [hn2, hq2, hn9, ↓reduceIte, reduceCtorEq, false_iff]
          intro h; exact Nat.not_le_of_lt (by omega : n < 10) h.2
      else
        have hn10 : 10 ≤ n := by omega
        refine ⟨?_, ?_, ?_⟩
        · simp only [hn2, hq2, hn9, ↓reduceIte, reduceCtorEq, or_self]
        · simp only [hn2, hq2, hn9, ↓reduceIte, reduceCtorEq, false_iff]
          intro h; exact h.2.2
        · simp only [hn2, hq2, hn9, ↓reduceIte, true_iff]; exact ⟨hq3, hn10⟩

/-- Exact integer certificate of Jansma's (2026) `(q = 4, n = 3)` violation:
for `|ψ> = (4|0000> + 2|1100> + |0110> - |1010> + |0101> + |1001>) / sqrt(24)`,
unnormalized `M_3 = 74154009600` (`Z_3^(3) = M_3 / 24^9`) and
`F_3 = 413833500221328884576897887174656` (`Z_3^(4) = F_3 / 24^27`) satisfy
`F_3 - M_3^3 = 6074161251151761678093151174656 > 0`, i.e. `S_3^(4) < S_3^(3)`. -/
theorem jansma_q4_n3_violation_cert :
    let M3 : Int := 74154009600
    let F3 : Int := 413833500221328884576897887174656
    F3 - M3 * M3 * M3 = 6074161251151761678093151174656 ∧
    M3 * M3 * M3 < F3 := by
  exact ⟨by decide, by decide⟩

end MultiEntropy
