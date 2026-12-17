import MultiEntropy.Basic

/-!
# Theorem 1: Renyi-2 Replica-Boundary Deficit & Sharp Two-Sided Bounds

Formalizes the finite integer-spectrum algebraic core of Theorem 3.1 and Proposition 3.2:
- For any non-negative integer list `spec` with a positive entry,
  `0 < sumSqList spec ≤ (sumList spec)^2 ≤ spec.length * sumSqList spec`.
- Exact equality `sumSqList spec = (sumList spec)^2` holds iff `AtMostOnePos spec`.
- Flat spectra attain the upper bound `(sumList)^2 = r * sumSqList`.
- Exact integer certificates for the linear cluster state `|C_4>`, the generic
  asymmetric 4-qubit witness `|psi_gen>`, the `(2, 3)` divisibility obstruction,
  and the `q = 3` divisibility witness `|psi_{2,3}>`.
-/

namespace MultiEntropy

/-- Universal Renyi-2 replica-boundary sandwich for any nonzero PSD spectrum `spec`
of `M_cut = L^dagger L` supported on `r = spec.length` modes. -/
theorem renyi2_replica_boundary_sandwich
    {spec : List Int} (hnn : AllNonneg spec) (hpos : ExistsPos spec) :
    0 < sumSqList spec ∧
    sumSqList spec ≤ sumList spec * sumList spec ∧
    sumList spec * sumList spec ≤ (spec.length : Int) * sumSqList spec :=
  ⟨sumSq_pos_of_existsPos hnn hpos, sumSq_le_sq_sum hnn, sq_sum_le_len_mul_sumSq spec⟩

/-- Exact saturation of Renyi-2 coarse-graining monotonicity iff `rank(M_cut) ≤ 1`. -/
theorem renyi2_saturation_iff_rank_le_one
    {spec : List Int} (hnn : AllNonneg spec) :
    sumSqList spec = sumList spec * sumList spec ↔ AtMostOnePos spec :=
  sumSq_eq_sq_sum_iff_atMostOnePos hnn

/-- Sharpness of the upper bound: a flat spectrum of length `r ≥ 1` with equal positive
eigenvalues `c > 0` attains `(Tr M)^2 = r * Tr(M^2)`. -/
theorem flat_spectrum_attains_upper_bound (r : Nat) (c : Int) :
    let spec := List.replicate r c
    sumList spec * sumList spec = (r : Int) * sumSqList spec := by
  induction r with
  | zero => simp [sumList, sumSqList]
  | succ k ih =>
    simp only [List.replicate_succ, sumList, sumSqList] at ih ⊢
    have hsum : sumList (List.replicate k c) = (k : Int) * c := by
      clear ih
      induction k with
      | zero => simp [sumList]
      | succ m ihm =>
        simp only [List.replicate_succ, sumList, ihm]
        have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hm, Int.add_mul, Int.one_mul]
        omega
    have hsq : sumSqList (List.replicate k c) = (k : Int) * (c * c) := by
      clear ih hsum
      induction k with
      | zero => simp [sumSqList]
      | succ m ihm =>
        simp only [List.replicate_succ, sumSqList, ihm]
        have hm : ((m + 1 : Nat) : Int) = (m : Int) + 1 := by omega
        rw [hm, Int.add_mul, Int.one_mul]
        omega
    rw [hsum, hsq]
    have hk : ((k + 1 : Nat) : Int) = (k : Int) + 1 := by omega
    rw [hk]
    have h1 : (c + (k : Int) * c) = ((k : Int) + 1) * c := by
      rw [Int.add_mul, Int.one_mul]
      omega
    have h2 : (c * c + (k : Int) * (c * c)) = ((k : Int) + 1) * (c * c) := by
      rw [Int.add_mul, Int.one_mul]
      omega
    rw [h1, h2]
    have h3 : (((k : Int) + 1) * c) * (((k : Int) + 1) * c) =
        ((k : Int) + 1) * (((k : Int) + 1) * (c * c)) := by
      rw [Int.mul_assoc, Int.mul_left_comm c ((k : Int) + 1) c]
    exact h3

/-- Exact rational certificate for the 4-qubit linear cluster state `|C_4>` (C-A-B-D):
`Z_2^(3) = 1/16`, `Z_2^(4) = 1/512`, proving strict deficit `Z_2^(4) < (Z_2^(3))^2`
despite `I(C:D) = 0`, and saturating the rank-2 bound `(Z_2^(3))^2 = 2 * Z_2^(4)`. -/
theorem cluster_C4_strict_deficit_cert :
    (1 : Int) * (16 * 16) < (1 * 1) * 512 ∧
    (1 : Int) * 512 = 2 * (16 * 16) := by
  exact ⟨by decide, by decide⟩

/-- Exact rational certificate for the generic asymmetric 4-qubit state:
`Z_2^(3) = 3015/32768`, `Z_2^(4) = 11601541/2147483648` satisfies
`0 < Z_2^(4) < (Z_2^(3))^2 ≤ 16 * Z_2^(4)`. -/
theorem generic_q4_sandwich_cert :
    (11601541 : Int) * (32768 * 32768) < (3015 * 3015) * 2147483648 ∧
    (3015 * 3015) * 2147483648 ≤ 16 * (11601541 * (32768 * 32768)) := by
  exact ⟨by decide, by decide⟩

/-- Exact divisibility obstruction arithmetic: if `s = r * t` with `r = 2`, `s` must be even;
hence `(r, s) = (2, 3)` cannot satisfy `s = 2 * t` for any `t : Nat`. -/
theorem divisibility_obstruction_2_3 : ∀ t : Nat, 2 * t ≠ 3 := by
  intro t h
  omega

/-- Exact rational certificate for the `q = 3` divisibility attainment witness `|psi_{2,3}>`
(`r_B = 2`, `r_C = 6 = 2 * 3`): `Z_2^(2) = 1/3`, `Z_2^(3) = 1/36`, attaining `(Z_2^(2))^2 = 4 * Z_2^(3)`. -/
theorem divisibility_r2_s6_cert :
    (1 : Int) * 36 = 4 * (3 * 3) := by
  decide

end MultiEntropy
