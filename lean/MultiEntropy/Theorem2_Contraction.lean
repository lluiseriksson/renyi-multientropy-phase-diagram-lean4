import MultiEntropy.Basic

/-!
# Theorem 4.1: Universal Single-Party Contraction Bound & Saturation Structure

Formalizes the finite integer-list algebraic core supporting Theorem 4.1:
- Weighted power contraction inequality `sum (w_i * lam_i)^n ≤ S^n * sum lam_i^n`
  for all `n ≥ 1`, non-negative spectra `lam`, and contraction ratios `0 ≤ w_i ≤ S`.
- Exact equality characterization: equality holds iff `w_i = S` on the positive support.
- Universal tensor-product multiplicativity `sumPowList n (tensorProd xs ys) =
  sumPowList n xs * sumPowList n ys`, underpinning star-product saturation `I(B:C) = 0`.
- Universal `GHZ_q` strict deficit for ALL `q ≥ 3` and ALL `n ≥ 2`.
-/

namespace MultiEntropy

def powInt (x : Int) : Nat → Int
  | 0 => 1
  | k + 1 => x * powInt x k

def sumPowList (n : Nat) : List Int → Int
  | [] => 0
  | x :: xs => powInt x n + sumPowList n xs

def sumWeightedPow (n : Nat) : List Int → List Int → Int
  | [], _ => 0
  | _, [] => 0
  | lam :: lams, w :: ws => powInt (w * lam) n + sumWeightedPow n lams ws

def scaleList (a : Int) : List Int → List Int
  | [] => []
  | y :: ys => (a * y) :: scaleList a ys

def tensorProd : List Int → List Int → List Int
  | [], _ => []
  | x :: xs, ys => scaleList x ys ++ tensorProd xs ys

def ContractionBounds (S : Int) : List Int → List Int → Prop
  | [], [] => True
  | lam :: lams, w :: ws => 0 ≤ lam ∧ 0 ≤ w ∧ w ≤ S ∧ ContractionBounds S lams ws
  | _, _ => False

def SaturatedOnSupport (S : Int) : List Int → List Int → Prop
  | [], [] => True
  | lam :: lams, w :: ws => (0 < lam → w = S) ∧ SaturatedOnSupport S lams ws
  | _, _ => False

theorem powInt_nonneg {x : Int} (hx : 0 ≤ x) : ∀ n : Nat, 0 ≤ powInt x n
  | 0 => by simp [powInt]
  | k + 1 => Int.mul_nonneg hx (powInt_nonneg hx k)

theorem powInt_pos {x : Int} (hx : 0 < x) : ∀ n : Nat, 0 < powInt x n
  | 0 => by simp [powInt]
  | k + 1 => Int.mul_pos hx (powInt_pos hx k)

theorem powInt_mul (a b : Int) : ∀ n : Nat, powInt (a * b) n = powInt a n * powInt b n
  | 0 => rfl
  | k + 1 => by
    simp only [powInt, powInt_mul a b k]
    rw [Int.mul_assoc a b, Int.mul_left_comm b (powInt a k), Int.mul_assoc]

theorem powInt_mono {a b : Int} (ha : 0 ≤ a) (hab : a ≤ b) :
    ∀ n : Nat, powInt a n ≤ powInt b n
  | 0 => Int.le_refl 1
  | k + 1 => by
    have hb : 0 ≤ b := Int.le_trans ha hab
    have ih := powInt_mono ha hab k
    have h1 : a * powInt a k ≤ b * powInt a k := Int.mul_le_mul_of_nonneg_right hab (powInt_nonneg ha k)
    have h2 : b * powInt a k ≤ b * powInt b k := Int.mul_le_mul_of_nonneg_left ih hb
    exact Int.le_trans h1 h2

theorem powInt_strict_mono {a b : Int} (ha : 0 ≤ a) (hab : a < b) :
    ∀ {n : Nat}, 1 ≤ n → powInt a n < powInt b n
  | 0, hn => by omega
  | 1, _ => by
    simp only [powInt, Int.mul_one]
    exact hab
  | k + 2, _ => by
    have hb : 0 < b := by omega
    have hstep := powInt_strict_mono ha hab (n := k + 1) (by omega)
    have h1 : a * powInt a (k + 1) ≤ b * powInt a (k + 1) :=
      Int.mul_le_mul_of_nonneg_right (Int.le_of_lt hab) (powInt_nonneg ha (k + 1))
    have h2 : b * powInt a (k + 1) < b * powInt b (k + 1) :=
      Int.mul_lt_mul_of_pos_left hstep hb
    exact Int.lt_of_le_of_lt h1 h2

/-- Universal Weyl-contraction power bound:
for any `n`, non-negative `lam`, and contraction ratios `0 ≤ w_i ≤ S`,
`sum (w_i * lam_i)^n ≤ S^n * sum lam_i^n`. -/
theorem sumWeightedPow_le (n : Nat) (S : Int) :
    ∀ {lams ws : List Int}, ContractionBounds S lams ws →
      sumWeightedPow n lams ws ≤ powInt S n * sumPowList n lams
  | [], [], _ => by
    change 0 ≤ powInt S n * 0
    rw [Int.mul_zero]
    exact Int.le_refl 0
  | lam :: lams, w :: ws, ⟨hlam, hw, hwS, hrest⟩ => by
    have ih := sumWeightedPow_le n S hrest
    simp only [sumWeightedPow, sumPowList, Int.mul_add]
    rw [powInt_mul w lam n]
    have hhead : powInt w n * powInt lam n ≤ powInt S n * powInt lam n :=
      Int.mul_le_mul_of_nonneg_right (powInt_mono hw hwS n) (powInt_nonneg hlam n)
    exact Int.add_le_add hhead ih
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

/-- Exact saturation characterization for `n ≥ 1`:
`sum (w_i * lam_i)^n = S^n * sum lam_i^n ↔ ∀ i, lam_i > 0 → w_i = S`. -/
theorem sumWeightedPow_eq_iff (n : Nat) (hn : 1 ≤ n) (S : Int) :
    ∀ {lams ws : List Int}, ContractionBounds S lams ws →
      (sumWeightedPow n lams ws = powInt S n * sumPowList n lams ↔ SaturatedOnSupport S lams ws)
  | [], [], _ =>
    ⟨fun _ => trivial, fun _ => by change 0 = powInt S n * 0; rw [Int.mul_zero]⟩
  | lam :: lams, w :: ws, ⟨hlam, hw, hwS, hrest⟩ => by
    have ih_le := sumWeightedPow_le n S hrest
    have hhead_le : powInt w n * powInt lam n ≤ powInt S n * powInt lam n :=
      Int.mul_le_mul_of_nonneg_right (powInt_mono hw hwS n) (powInt_nonneg hlam n)
    constructor
    · intro heq
      simp only [sumWeightedPow, sumPowList, Int.mul_add, powInt_mul] at heq
      have hhead_eq : powInt w n * powInt lam n = powInt S n * powInt lam n := by
        apply Int.le_antisymm hhead_le
        have h2 : powInt S n * powInt lam n + powInt S n * sumPowList n lams ≤
            powInt w n * powInt lam n + powInt S n * sumPowList n lams := by
          rw [← heq]
          exact Int.add_le_add_left ih_le (powInt w n * powInt lam n)
        exact Int.le_of_add_le_add_right h2
      have htail_eq : sumWeightedPow n lams ws = powInt S n * sumPowList n lams := by
        rw [hhead_eq] at heq
        exact Int.add_left_cancel heq
      have htail_sat := (sumWeightedPow_eq_iff n hn S hrest).mp htail_eq
      refine ⟨?_, htail_sat⟩
      intro hlam_pos
      if hEq : w = S then
        exact hEq
      else
        have hLt : w < S := by omega
        have hstrict := powInt_strict_mono hw hLt hn
        have hmul := Int.mul_lt_mul_of_pos_right hstrict (powInt_pos hlam_pos n)
        exact False.elim ((Int.ne_of_lt hmul) hhead_eq)
    · intro ⟨hhead_sat, htail_sat⟩
      have htail_eq := (sumWeightedPow_eq_iff n hn S hrest).mpr htail_sat
      simp only [sumWeightedPow, sumPowList, Int.mul_add, powInt_mul]
      if hpos : 0 < lam then
        rw [hhead_sat hpos, htail_eq]
      else
        have hlam0 : lam = 0 := Int.le_antisymm (Int.not_lt.mp hpos) hlam
        have hpow0 : powInt 0 n = 0 := by
          cases n with
          | zero => exact False.elim (Nat.not_succ_le_zero 0 hn)
          | succ k => simp [powInt]
        rw [hlam0, hpow0, Int.mul_zero, Int.mul_zero, htail_eq]
  | [], _ :: _, h => False.elim h
  | _ :: _, [], h => False.elim h

private theorem sumPowList_append (n : Nat) :
    ∀ xs ys : List Int, sumPowList n (xs ++ ys) = sumPowList n xs + sumPowList n ys
  | [], ys => by simp [sumPowList]
  | x :: xs, ys => by
    simp only [List.cons_append, sumPowList, sumPowList_append n xs ys]
    omega

private theorem sumPowList_scaleList (n : Nat) (a : Int) :
    ∀ ys : List Int, sumPowList n (scaleList a ys) = powInt a n * sumPowList n ys
  | [] => by simp [scaleList, sumPowList]
  | y :: ys => by
    simp only [scaleList, sumPowList, sumPowList_scaleList n a ys, powInt_mul, Int.mul_add]

/-- Universal tensor-product multiplicativity:
`sumPowList n (xs ⊗ ys) = sumPowList n xs * sumPowList n ys` for all `n, xs, ys`.
Formalizes star-product saturation `rho_{BC} = rho_B ⊗ rho_C => Z_n^(3) = (Tr rho_A^n)^n`. -/
theorem sumPowList_tensorProd (n : Nat) :
    ∀ xs ys : List Int, sumPowList n (tensorProd xs ys) = sumPowList n xs * sumPowList n ys
  | [], ys => by simp [tensorProd, sumPowList]
  | x :: xs, ys => by
    simp only [tensorProd, sumPowList, sumPowList_append, sumPowList_scaleList,
      sumPowList_tensorProd n xs ys, Int.add_mul]

/-- Universal `GHZ_q` strict deficit for ALL `q ≥ 3` and ALL `n ≥ 2`:
`Z_n^(q)(GHZ_q) = 2^{1 - n^{q-1}} < (2^{1-n})^{n^{q-2}} = (Tr rho_{A_1}^n)^{n^{q-2}}`,
equivalently `(n - 1) * n^(q - 2) < n^(q - 1) - 1`. -/
theorem ghz_strict_deficit_exponent (q n : Nat) (hq : 3 ≤ q) (hn : 2 ≤ n) :
    (n - 1) * n ^ (q - 2) < n ^ (q - 1) - 1 := by
  have hq1 : q - 1 = (q - 2) + 1 := by omega
  have hq2 : 1 ≤ q - 2 := by omega
  have hpow : 2 ≤ n ^ (q - 2) := by
    have h1 : n ^ 1 ≤ n ^ (q - 2) := Nat.pow_le_pow_right (by omega) hq2
    simp only [Nat.pow_one] at h1
    omega
  rw [hq1, Nat.pow_succ]
  have hdist : (n - 1) * n ^ (q - 2) + n ^ (q - 2) = n ^ (q - 2) * n := by
    rw [Nat.mul_comm (n ^ (q - 2)) n]
    have hsub : (n - 1) + 1 = n := by omega
    calc
      (n - 1) * n ^ (q - 2) + n ^ (q - 2)
          = (n - 1) * n ^ (q - 2) + 1 * n ^ (q - 2) := by rw [Nat.one_mul]
      _ = ((n - 1) + 1) * n ^ (q - 2) := by rw [Nat.add_mul]
      _ = n * n ^ (q - 2) := by rw [hsub]
  omega

end MultiEntropy
