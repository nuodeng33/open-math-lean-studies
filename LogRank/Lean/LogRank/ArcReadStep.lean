module

public import LogRank.ArcReadMixed

/-! A change in either direction is controlled by the other single slot and the
next order.  The additional power of the radius pays the norm of the binary map. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Arc

open Finset Real
open scoped Classical
open Equiv Matrix Jet Compression
open scoped ComplexConjugate
variable {Z : Type} [Fintype Z] {d k n m s : ℕ}
    {f : Coef Z d} {X A L : ℝ} {G H K : Op Z d} {B : Bi Z d}


private theorem two_cost {I J : Type} [Fintype I] [Fintype J]
    {C : Matrix I J ℝ} (hc : Cost C (A^2)) (u v : I → ℝ) (w : J → ℝ)
    (h : v = u - (1/2:ℝ) • (C *ᵥ w)) :
    en v ≤ 2*(en u + A^2 * en w) ∧ en u ≤ 2*(en v + A^2 * en w) := by
  have hw : en ((1/2:ℝ) • (C *ᵥ w)) ≤ A^2 * en w := by
    rw [en_factor]
    exact (mul_le_of_le_one_left (en_nn _) (by norm_num)).trans (hc w)
  constructor
  · rw [h]
    exact (en_diff _ _).trans
      (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by norm_num))
  have hh : u = v + (1/2:ℝ) • (C *ᵥ w) := by rw [h,sub_add_cancel]
  rw [hh]
  exact (en_add _ _).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl hw) (by norm_num))

private theorem sum_both {I J : Type} [Fintype I] [Fintype J]
    (u v w : I → J → ℝ) (h : ∀ i j, u i j ≤ 2*(v i j + A^2 * w i j)) :
    ∑ i, ∑ j, u i j ≤ 2*((∑ i, ∑ j, v i j) + A^2 * (∑ i, ∑ j, w i j)) := by
  simp only [mul_sum,← sum_add_distrib]
  exact sum_le_sum fun i _ => sum_le_sum fun j _ => h i j

def rated (L : ℝ) (H K : Op Z d) (f : Coef Z d) (n m : ℕ) : ℝ :=
  L^(2*(n+m)) * both H K f n m

private theorem rate_le {u v w : ℝ} (h : u ≤ 2*(v + A^2 * w)) (hw : 0 ≤ w)
    (ha : 1 ≤ A) (hl : A ≤ L) (s : ℕ) :
    L^(2*s) * u ≤ 2*(L^(2*s)*v + L^(2*(s+1))*w) := by
  have ha' : 0 ≤ A := le_trans zero_le_one ha
  have hl' : 0 ≤ L := le_trans ha' hl
  have he : u ≤ 2*(v + L^2 * w) :=
    h.trans (mul_le_mul_of_nonneg_left
      (add_le_add le_rfl (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ha' hl 2) hw))
      (by norm_num))
  apply (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ L^(2*s))).trans_eq
  rw [show 2*(s+1) = 2*s+2 by omega,pow_add]
  ring

theorem rated_step {C : Bi Z d} (hc : Cost C (A^2)) (ha : 1 ≤ A) (hl : A ≤ L)
    (he : ∀ z, testSlot K f z = testSlot H f z -
      (1/2:ℝ) • (C *ᵥ testSlot (probePair H) f z)) (n m : ℕ) :
    rated L H K f n (m+1) ≤ 2*(rated L H K f (n+1) m + rated L H K f (n+2) m) ∧
    rated L H K f (n+1) m ≤ 2*(rated L H K f n (m+1) + rated L H K f (n+2) m) := by
  have hw : 0 ≤ both H K f (n+2) m := by
    exact sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _
  unfold rated
  rw [show n+(m+1)=n+1+m by omega,show n+2+m=(n+1+m)+1 by omega]
  constructor
  · apply rate_le _ hw ha hl
    rw [both_right,both_left,both_double]
    apply sum_both
    intro x y
    exact (two_cost hc _ _ _ (he _)).1
  · apply rate_le _ hw ha hl
    rw [both_left,both_right,both_double]
    apply sum_both
    intro x y
    exact (two_cost hc _ _ _ (he _)).2

end LogRank.Square.Fast.Arc
