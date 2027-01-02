module

public import LogRank.MarbleBase

/-! Keep each nonnegative term below a real exponential. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Marble

open Real Finset Square.Fast.Brook
open scoped Classical
variable {K d h j N : ℕ} {J ρ ε δ b κ₀ κ₁ T t u : ℝ}

structure Cap (x v : ℝ) : Prop where
  nonneg : 0 ≤ x
  bound : x ≤ exp v

namespace Cap

variable {x y u v a : ℝ}

theorem weak (hx : Cap x u) (h : u ≤ v) : Cap x v :=
  ⟨hx.nonneg,hx.bound.trans (exp_le_exp.mpr h)⟩

theorem cut (hx : Cap x u) (h : 0 ≤ y) (hy : y ≤ x) : Cap y u :=
  ⟨h,hy.trans hx.bound⟩

theorem mul (hx : Cap x u) (hy : Cap y v) : Cap (x*y) (u+v) := by
  refine ⟨mul_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [exp_add]
  exact mul_le_mul hx.bound hy.bound hy.nonneg (exp_pos _).le

theorem sq (hx : Cap x u) : Cap (x^2) (2*u) := by
  rw [pow_two,two_mul]
  exact hx.mul hx

theorem pow (hx : Cap x u) (n : ℕ) : Cap (x^n) ((n:ℝ)*u) := by
  refine ⟨pow_nonneg hx.nonneg n,?_⟩
  rw [exp_natCast_mul]
  exact pow_le_pow_left₀ hx.nonneg hx.bound _

theorem add (hx : Cap x u) (hy : Cap y v) {b : ℝ}
    (hu : u ≤ b) (hv : v ≤ b) (ha : 1 ≤ a) : Cap (x+y) (b+a) := by
  refine ⟨add_nonneg hx.nonneg hy.nonneg,?_⟩
  rw [exp_add]
  refine (add_le_add (hx.weak hu).bound (hy.weak hv).bound).trans ?_
  rw [← mul_two]
  exact mul_le_mul_of_nonneg_left (by linarith only [add_one_le_exp a,ha]) (exp_pos _).le

theorem exponential (u : ℝ) : Cap (exp u) u := ⟨(exp_pos _).le,le_rfl⟩

theorem unit (hx : 0 ≤ x) (hx' : x ≤ 1) : Cap x 0 :=
  ⟨hx,hx'.trans_eq exp_zero.symm⟩

theorem small (hx : 0 ≤ x) (h : x ≤ u+1) : Cap x u :=
  ⟨hx,h.trans (add_one_le_exp _)⟩

theorem log (hx : 0 < x) (h : Real.log x ≤ u) : Cap x u :=
  ⟨hx.le,(Real.log_le_iff_le_exp hx).mp h⟩

end Cap

end LogRank.Marble
