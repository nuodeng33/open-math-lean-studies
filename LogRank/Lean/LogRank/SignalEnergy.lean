module

public import LogRank.SignalResidual

/-! The expected product with the indicator of the predicted color
is exactly the two-way interaction energy. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive SparsePhase

variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {p : X → ℝ} {q : Y → ℝ} {f : X → Y → Bool} {b : Bool}

omit [Nonempty X] [Nonempty Y] in
theorem second_field (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    expectation (W * (fun x _ => field W q x)) p q =
      variation W p q + (expectation W p q)^2 := by
  have he (x : X) :
      field (W * (fun i (_ : Y) => field W q i)) q x = field W q x ^ 2 := by
    rw [sq]
    unfold field avg
    simp only [Pi.mul_apply]
    simp only [← mul_assoc,← sum_mul]
    ring
  rw [expectation_field (W*_)]
  simp only [he,variation,sub_add_cancel]

theorem interaction_eq (hp : Law p) (hq : Law q) (f : X → Y → Bool) (b : Bool) :
    expectation (yes f b * residual (bad f b) p q) p q =
      interaction (bad f b) p q := by
  let W := bad f b
  let A (x : X) (_ : Y) := field W q x
  let B (_ : X) (y : Y) := field (Function.swap W) p y
  have hu : expectation (W*A) p q = variation W p q + (expectation W p q)^2 :=
    second_field W _ _
  have hv : expectation (W*B) p q =
      variation (Function.swap W) q p + (expectation W p q)^2 := by
    rw [← expectation_swap (W*B)]
    have hh := second_field (Function.swap W) q p
    rw [expectation_swap W p q] at hh
    exact hh
  have hz : expectation (residual W p q) p q = 0 := by
    rw [residual_expect W _ _ hp hq,difference]
    ring
  have he : yes f b * residual W p q =
      residual W p q - (W*A + W*B - (expectation W p q) • W - W) := by
    funext x y
    simp only [Pi.mul_apply,Pi.add_apply,Pi.sub_apply,Pi.smul_apply,smul_eq_mul,
      residual,A,B,W,bad,yes,entry]
    split <;> ring
  change expectation (yes f b * residual W p q) p q = interaction W p q
  rw [he,expect_sub,expect_sub,expect_sub,expect_add,hz,hu,hv,expect_mul,interaction]
  ring

end LogRank.Signal
