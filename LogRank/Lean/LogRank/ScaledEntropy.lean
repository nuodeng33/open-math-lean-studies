module

public import LogRank.LiftPriors

/-! Charging an unnormalized nonnegative density against a prior.
Normalizing it can only decrease the combined charge. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a : I → ℝ} {c : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

def loss (t : ℝ) := t*Real.log t - t + 1

theorem loss_nonneg {t : ℝ} (h : 0 ≤ t) : 0 ≤ loss t := by
  unfold loss
  linarith only [entropy_lb h]

theorem likelihood_mean (h : ∀ x, 0 < p x) (hu : Law u) : mean p (u / p) = 1 := by
  simp only [mean,Pi.div_apply,mul_div_cancel₀ _ (h _).ne',avg,hu.total,div_self
    (by positivity : (Fintype.card X:ℝ) ≠ 0)]

omit [Nonempty X] in
theorem likelihood_loss (hp : Law p) (h : ∀ x, 0 < p x) (hu : Law u) :
    mean p (loss ∘ (u / p)) = relative u p := by
  have he x : p x * loss (u x/p x) =
      u x * Real.log (u x) - u x*Real.log (p x) - u x + p x := by
    by_cases he : u x = 0
    · simp [he,loss]
    rw [loss,Real.log_div he (h x).ne']
    field_simp [(h x).ne']
  unfold mean relative div avg
  simp only [Function.comp_apply,Pi.div_apply,he,sum_add_distrib,sum_sub_distrib,hp.total,hu.total,sub_add_cancel,sub_div]

theorem scaled_loss (hp : Law p) (h : ∀ x, 0 < p x) (hu : Law u)
    {m : ℝ} (hm : 0 < m) :
    mean p (fun x => loss (m*(u x/p x))) = m*relative u p + loss m := by
  have he (x : X) : p x * loss (m*(u x/p x)) =
      m*(p x*loss (u x/p x)) + m*Real.log m*u x + (1-m)*p x := by
    by_cases he : u x = 0
    · simp [he,loss]; ring
    rw [loss,Real.log_mul hm.ne' (div_ne_zero he (h x).ne'),loss]
    field_simp [(h x).ne']
    ring
  rw [← likelihood_loss hp h hu,mean,mean,avg,avg]
  simp only [he,Pi.div_apply,Function.comp_apply,sum_add_distrib,← mul_sum,hu.total,hp.total]
  unfold loss
  field_simp
  ring

end LogRank.Signal
