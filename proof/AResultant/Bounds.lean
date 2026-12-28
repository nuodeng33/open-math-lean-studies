module

public import AResultant.Sylvester

/-! A-QUADRIC-INFINITY §2. The two weighted bounds on the actual resultant. -/
@[expose] public section
namespace MultiplicationBudget.AResultant
open Polynomial Matrix
noncomputable section

variable {R : Type*} [CommRing R]

theorem degree38 (f g : R[X][X])
    (hf : ∀ k ≤ 6, (f.coeff k).natDegree ≤ dx k)
    (hg : ∀ k ≤ 5, (g.coeff k).natDegree ≤ dy k) :
    (resultant f g 6 5).natDegree ≤ 38 := by
  rw [←det_rows]
  apply weighted_degree _ rowD colD sumD
  intro i j
  induction i using Fin.addCases with
  | left i =>
    rw [rows_left]
    split_ifs with h
    · exact fun _ => (Nat.add_le_add_right (hf (j.val-i.val) (by omega)) _).trans (leftD i j h)
    exact fun hz => (hz rfl).elim
  | right i =>
    rw [rows_right]
    split_ifs with h
    · exact fun _ => (Nat.add_le_add_right (hg (j.val-i.val) (by omega)) _).trans (rightD i j h)
    exact fun hz => (hz rfl).elim

theorem factor8 [IsDomain R] (z g : R[X]) (c : R) (hc : c ≠ 0)
    (hz : ∀ k ≤ 6, c ^ dz k ∣ z.coeff k)
    (hg : ∀ k ≤ 5, c ^ ey k ∣ g.coeff k) :
    c ^ 8 ∣ resultant z g 6 5 := by
  rw [←det_rows]
  apply weighted_factor _ c hc rowE colE sumE
  intro i j
  induction i using Fin.addCases with
  | left i =>
    rw [rows_left]
    split_ifs with h
    · apply (pow_dvd_pow c (leftE i j h)).trans
      rw [pow_add]
      exact mul_dvd_mul (hz (j.val-i.val) (by omega)) (dvd_refl _)
    simp
  | right i =>
    rw [rows_right]
    split_ifs with h
    · apply (pow_dvd_pow c (rightE i j h)).trans
      rw [pow_add]
      exact mul_dvd_mul (hg (j.val-i.val) (by omega)) (dvd_refl _)
    simp

end
end MultiplicationBudget.AResultant
