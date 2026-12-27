module

public import LogRank.SignalPeak

/-! For a centered payoff, the logarithm of the partition sum
equals the relative entropy of the prior against the tilted law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {W : X → Y → ℝ} {p u : X → ℝ} {q v : Y → ℝ}
    {f : X → Y → Bool} {b : Bool} {H : ℕ}

def scaledResidual (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ) (H : ℕ) :=
  ((H:ℝ) / interaction (bad f b) p q) • residual (bad f b) p q

omit [Fintype X] [Nonempty X] [Nonempty Y] in
theorem field_scale (W : X → Y → ℝ) (v : Y → ℝ) (c : ℝ) :
    field (c • W) v = c • field W v := by
  funext x
  simp only [field,avg,Pi.smul_apply,smul_eq_mul,← mul_div_assoc,mul_sum]
  exact congrArg (fun z : ℝ => z / Fintype.card Y) (sum_congr rfl fun _ _ => by ring)

omit [Nonempty Y] in
theorem tilted_reverse (hp : Law p) (h : ∀ x, 0 < p x)
    (hz : expectation W p v = 0) :
    transform p (field W v) = relative p (tiltedLaw p (field W v)) := by
  have he := transform_identity h (field W v) hp
  rw [← expectation_field W p v,relative_self,hz] at he
  linarith only [he]

omit [Nonempty X] [Nonempty Y] in
theorem response_eq (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (q : Y → ℝ)
    (H : ℕ) (u : X → ℝ) :
    response f b p q H u = field (Function.swap (scaledResidual f b p q H)) u := by
  unfold scaledResidual
  change _ = field (((H:ℝ) / interaction (bad f b) p q) • Function.swap (residual (bad f b) p q)) u
  rw [field_scale]
  rfl

theorem transform_reverse (hq : Law q) (h : ∀ y, 0 < q y) (hu : Law u)
    (f : X → Y → Bool) (b : Bool) (p : X → ℝ) (H : ℕ) :
    transform q (response f b p q H u) =
      relative q (tiltedLaw q (response f b p q H u)) := by
  rw [response_eq]
  apply tilted_reverse hq h
  rw [expectation_swap,scaledResidual,expect_mul,residual_expect _ _ _ hu hq,difference]
  ring

end LogRank.Signal
