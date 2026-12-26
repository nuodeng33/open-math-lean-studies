module

public import TensorFrontiers.TR19.Small.Octonion.Norm

/-! Truncation realizes the XOR score in every cuboid of side lengths at most eight. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset TensorFrontiers.TR19.Pencil
open scoped Matrix

namespace TensorFrontiers.TR19.Small

variable {a b c : ℕ}

namespace Octonion

def truncate (A : Table a b 8) (hc : c ≤ 8) : Table a b c :=
  fun i => Matrix.of fun j k => A i j (Fin.castLE hc k)

theorem truncate_apply (A : Table a b 8) (hc : c ≤ 8) (x : Fin a → ℝ)
    (y : Fin b → ℝ) :
    y ᵥ* slice (truncate A hc) x = fun k => (y ᵥ* slice A x) (Fin.castLE hc k) := by
  funext k
  change (∑ j, y j * slice (truncate A hc) x j k) =
    ∑ j, y j * slice A x j (Fin.castLE hc k)
  simp only [slice, truncate, Matrix.sum_apply, Matrix.smul_apply, Matrix.of_apply]

theorem truncated_norm (hc : c ≤ 8) (x : Fin 8 → ℝ) :
    vecSq (fun k => x (Fin.castLE hc k)) ≤ vecSq x := by
  unfold vecSq
  calc
    _ = ∑ k ∈ univ.image (Fin.castLE hc), x k ^ 2 := by
      rw [Finset.sum_image (Fin.castLE_injective hc).injOn]
    _ ≤ _ := Finset.sum_le_sum_of_subset_of_nonneg (subset_univ _)
      (fun k _ _ => sq_nonneg (x k))

theorem feasible (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) :
    Feasible (truncate (full ha hb) hc) := by
  intro x y
  rw [truncate_apply, ← full_norm ha hb]
  exact truncated_norm hc _

theorem row_norm (i j : Fin 8) (hc : c ≤ 8) :
    vecSq (fun k => row i j (Fin.castLE hc k)) =
      if (i.val ^^^ j.val) < c then 1 else 0 := by
  unfold vecSq
  by_cases h : (i.val ^^^ j.val) < c
  · let k : Fin c := ⟨i.val ^^^ j.val,h⟩
    have hk : Fin.castLE hc k = index i j := rfl
    rw [ite_eq_left h, Fintype.sum_eq_single k]
    · change row i j (Fin.castLE hc k) ^ 2 = 1
      rw [hk, row, Pi.single_eq_same, sign_sq]
    intro v hv
    have hne : Fin.castLE hc v ≠ index i j :=
      fun he => hv (Fin.castLE_injective hc (he.trans hk.symm))
    simp [row, hne]
  rw [ite_eq_right h]
  apply Finset.sum_eq_zero
  intro v _
  have hne : Fin.castLE hc v ≠ index i j := by
    intro he
    have hh : v.val = (i.val ^^^ j.val) := congrArg Fin.val he
    exact h (hh ▸ v.isLt)
  simp [row, hne]

theorem truncated_mass (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) :
    mass (truncate (full ha hb) hc) = (score a b c : ℝ) := by
  unfold mass score
  rw [Nat.cast_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [matSq, Nat.cast_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  change vecSq (fun k => row (Fin.castLE ha i) (Fin.castLE hb j) (Fin.castLE hc k)) = _
  rw [row_norm]
  by_cases h : (i.val ^^^ j.val) < c <;> simp [h]

end Octonion

/-- Restriction of the three coordinate sets of octonion multiplication. -/
theorem octonion {a b c : ℕ} (ha : a ≤ 8) (hb : b ≤ 8) (hc : c ≤ 8) :
    ∃ A : Table a b c, Feasible A ∧ mass A = (score a b c : ℝ) :=
  ⟨_, Octonion.feasible ha hb hc, Octonion.truncated_mass ha hb hc⟩

end TensorFrontiers.TR19.Small
