module

public import LogRank.EntropyCriterion

/-! Centering kills all one-input offsets. The energy that occurs
in the entropy criterion is the actual weighted mean square. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

omit [Nonempty X] in
theorem field_residual (W : X → Y → ℝ) (p : X → ℝ) (hq : Law q) (x : X) :
    field (residual W p q) q x = 0 := by
  have he := expectation_field (Function.swap W) q p
  rw [expectation_swap W p q] at he
  have hs : avg (fun j => q j*field W q x) = field W q x := by
    rw [avg,← sum_mul,hq.total,mul_div_cancel_left₀ _ (by positivity)]
  have ht : avg (fun j => q j*expectation W p q) = expectation W p q := by
    rw [avg,← sum_mul,hq.total,mul_div_cancel_left₀ _ (by positivity)]
  have hd : field (residual W p q) q x =
      avg (fun j => q j*field W q x) +
      avg (fun j => q j*field (Function.swap W) p j) -
      avg (fun j => q j*expectation W p q) - field W q x := by
    rw [field]
    simp only [residual,mul_sub,mul_add,avg,sum_sub_distrib,sum_add_distrib,sub_div,add_div]
    rfl
  rw [hd,hs,ht,← he]
  ring

omit [Nonempty X] [Nonempty Y] in
theorem swap_residual (W : X → Y → ℝ) (p : X → ℝ) (q : Y → ℝ) :
    Function.swap (residual W p q) = residual (Function.swap W) q p := by
  funext y x
  change residual W p q x y = _
  rw [residual,residual,expectation_swap W p q,add_comm (field W q x)]

omit [Nonempty X] in
theorem offset_left (W : X → Y → ℝ) (p : X → ℝ) (hq : Law q) (A : X → ℝ) :
    expectation ((fun i _ => A i) * residual W p q) p q = 0 := by
  have he (i : X) : field ((fun x (_ : Y) => A x) * residual W p q) q i =
      A i * field (residual W p q) q i := by
    unfold field avg
    simp only [Pi.mul_apply,← mul_div_assoc,mul_sum]
    apply congrArg (fun z : ℝ => z / Fintype.card Y)
    exact sum_congr rfl fun _ _ => by ring
  rw [expectation_field]
  simp only [he,field_residual W p hq,mul_zero,avg,sum_const_zero,zero_div]

omit [Nonempty Y] in
theorem offset_right (W : X → Y → ℝ) (hp : Law p) (q : Y → ℝ) (B : Y → ℝ) :
    expectation ((fun _ j => B j) * residual W p q) p q = 0 := by
  have he := offset_left (Function.swap W) q hp B
  rw [← swap_residual W p q] at he
  exact (expectation_swap ((fun _ j => B j) * residual W p q) p q).symm.trans he

theorem interaction_square (hp : Law p) (hq : Law q) (f : X → Y → Bool) (b : Bool) :
    expectation (residual (bad f b) p q * residual (bad f b) p q) p q =
      interaction (bad f b) p q := by
  let W := bad f b
  let A (x : X) := field W q x - 1
  let B (y : Y) := field (Function.swap W) p y - expectation W p q
  have he : residual W p q =
      (fun i _ => A i) + (fun _ j => B j) + yes f b := by
    funext x y
    simp only [Pi.add_apply,residual,A,B,W,yes,SparsePhase.entry]
    split <;> ring
  rw [← interaction_eq hp hq]
  change expectation (residual W p q * residual W p q) p q = _
  conv_lhs => arg 1; arg 1; rw [he]
  rw [add_mul,add_mul,expect_add,expect_add,offset_left W p hq,offset_right W hp q,
    zero_add,zero_add]

end LogRank.Signal
