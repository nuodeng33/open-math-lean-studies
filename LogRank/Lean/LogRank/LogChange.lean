module

public import LogRank.LogDiscount

/-! The logarithmic loss passes through an arbitrary likelihood
change, separately on each side. No tail truncation is needed. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open LogRank.Positive Finset
variable {X Y : Type} {W Z : X → Y → ℝ} {u : X → ℝ} {v : Y → ℝ}
    {c : ℝ}

def logCharge (x : ℝ) := 2*Real.log (1+x)

theorem Discount.swap (h : Discount W Z c) :
    Discount (Function.swap W) (Function.swap Z) c := by
  intro d hd S T
  rw [box,sum_comm]
  exact h d hd T S

theorem Discount.left (h : Discount W Z c) (hc : 0 ≤ c)
    (hz : ∀ x y, 0 ≤ Z x y) (hu : ∀ x, 0 ≤ u x) :
    Discount (fun x y => u x*(W x y-logCharge (u x)*Z x y))
      (fun x y => u x*Z x y) c := by
  intro d hd S T
  have hp : 0 < d := by linarith
  let f x := ∑ y ∈ T, (W x y-Real.log d*Z x y)
  let g x := ∑ y ∈ T, Z x y
  have hg x : 0 ≤ g x := sum_nonneg fun y _ => hz x y
  have hh (A : Finset X) (m : ℝ) (hm : 0 ≤ m) :
      (∑ x ∈ A, (f x-2*Real.log (1+m)*g x)) ≤ c/d/(1+m)^2 := by
    have h1 : 1 ≤ 1+m := by linarith
    rw [show c/d/(1+m)^2 = c/(d*(1+m)^2) by simp only [div_eq_mul_inv,mul_inv,mul_assoc]]
    have hj := h (d*(1+m)^2) (one_le_mul_of_one_le_of_one_le hd (one_le_pow₀ h1)) A T
    rw [Real.log_mul hp.ne' (by positivity),Real.log_pow] at hj
    push_cast at hj
    apply le_trans _ hj
    apply le_of_eq
    unfold f g box
    simp only [mul_sum,← sum_sub_distrib]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  have hr := layer (u := u) hg (div_nonneg hc hp.le) hh S (s := 0) le_rfl
    (fun x _ => hu x)
  rw [add_zero,div_one] at hr
  apply le_trans _ hr
  apply le_of_eq
  unfold f g box logCharge
  simp only [sub_zero,mul_sum,← sum_sub_distrib]
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

theorem Discount.right (h : Discount W Z c) (hc : 0 ≤ c)
    (hz : ∀ x y, 0 ≤ Z x y) (hv : ∀ y, 0 ≤ v y) :
    Discount (fun x y => v y*(W x y-logCharge (v y)*Z x y))
      (fun x y => v y*Z x y) c :=
  (h.swap.left hc (fun y x => hz x y) hv).swap

end LogRank.Signal
