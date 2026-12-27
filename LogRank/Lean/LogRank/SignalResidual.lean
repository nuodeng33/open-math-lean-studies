module

public import LogRank.ProductTest

/-! Center both coordinates of a real table. The sign of the
residual is chosen so that a positive payoff reduces error. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W Z : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}

def residual (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) (x : X) (y : Y) :=
  field W q x + field (Function.swap W) p y - expectation W p q - W x y

omit [Nonempty X] [Nonempty Y] in
theorem expect_add (u : X → ℝ) (v : Y → ℝ) (W Z : X → Y → ℝ) :
    expectation (W+Z) u v = expectation W u v + expectation Z u v := by
  rw [expectation,mul_add,mass,box_add,add_div]
  rfl

omit [Nonempty X] [Nonempty Y] in
theorem expect_sub (u : X → ℝ) (v : Y → ℝ) (W Z : X → Y → ℝ) :
    expectation (W-Z) u v = expectation W u v - expectation Z u v := by
  simp only [expectation,mass,box,Pi.mul_apply,Pi.sub_apply,mul_sub,sum_sub_distrib,sub_div]

omit [Nonempty X] [Nonempty Y] in
theorem expect_mul (u : X → ℝ) (v : Y → ℝ) (A : ℝ) (W : X → Y → ℝ) :
    expectation (A • W) u v = A*expectation W u v := by
  simp only [expectation,mass,box,Pi.mul_apply,Pi.smul_apply,smul_eq_mul,mul_sum,← mul_div_assoc]
  apply congrArg (fun z : ℝ => z / area X Y)
  exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring

omit [Nonempty X] in
theorem expect_x (u : X → ℝ) (hv : Law v) (a : X → ℝ) :
    expectation (fun i _ => a i) u v = avg (fun i => u i*a i) := by
  rw [expectation_field]
  have he (i : X) : field (fun x (_ : Y) => a x) v i = a i := by
    rw [field,avg,← sum_mul,hv.total,mul_div_cancel_left₀ _ (by positivity)]
  simp only [he]

theorem expect_const (hu : Law u) (hv : Law v) (c : ℝ) :
    expectation (fun _ _ => c) u v = c := by
  rw [expect_x _ hv,avg,← sum_mul,hu.total,mul_div_cancel_left₀ _ (by positivity)]

theorem residual_expect (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ)
    (hu : Law u) (hv : Law v) :
    expectation (residual W p q) u v = difference W p q u v := by
  let A (x : X) (_ : Y) := field W q x
  let B (_ : X) (y : Y) := field (Function.swap W) p y
  have he : residual W p q = A+B-(fun (_ : X) (_ : Y) => expectation W p q)-W := by
    funext i j; rfl
  rw [he,expect_sub,expect_sub,expect_add,expect_const hu hv]
  have h₁ : expectation A u v = expectation W u q :=
    (expect_x u hv (field W q)).trans (expectation_field W u q).symm
  have h₂ : expectation B u v = expectation W p v := by
    rw [← expectation_swap B u v]
    exact (expect_x v hu (field (Function.swap W) p)).trans
      ((expectation_field (Function.swap W) v p).symm.trans (expectation_swap W p v))
  rw [h₁,h₂]
  rfl

end LogRank.Signal
