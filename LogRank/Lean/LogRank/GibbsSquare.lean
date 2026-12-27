module

public import LogRank.MoveDifference

/-! At a Gibbs optimum both likelihoods have bounded second
moment under the original uniform measure. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

open Correlation

theorem Opt.squared_likelihood {e : ℝ} {K t : ℕ} (hc : Calibrated f b K t e)
    (h : Opt (gain f b e (Correlation.exponent K t)) p q) :
    avg (fun x => p x ^ 2) ≤ Real.exp (5/2) := by
  have hp (i) : 0 < p i := by rw [h.left_gibbs]; exact gibbs_pos _ _
  have he : transform (fun _ => 1) (fun x => 2 * Real.log (p x)) ≤ 5/2 := by
    apply (transform_le_iff (fun _ => zero_lt_one) _ _).mpr
    intro u hu
    have hl := h.line hu
    have hy := h.best _ _ (uniform _) (uniform _)
    rw [gain_uniform hc] at hy
    have hz := tilted hc hu h.right (z := 1)
      (fun _ _ => ⟨zero_le_one,le_rfl⟩) le_rfl LogRank.Positive.Cost.one
    rw [mul_one,Real.log_one,zero_mul,add_zero] at hz
    have hd : expectation (gain f b e (Correlation.exponent K t)) u q ≤
        5+2*(div u+div q) := (div_le_iff₀ (area_pos X Y)).mpr hz
    have hs : avg (fun x => u x * (2*Real.log (p x))) =
        2 * avg (fun x => u x*Real.log (p x)) := mean_scale u (fun x => Real.log (p x)) 2
    rw [value,relative] at hl
    rw [hs,relative]
    simp only [Real.log_one,mul_zero,show avg (fun _ : X => 0) = 0 by simp [avg]]
    linarith only [hl,hy,hd,h.right.div_nonneg]
  have ht : avg (fun x => p x ^ 2) = Real.exp
      (transform (fun _ => 1) (fun x => 2 * Real.log (p x))) := by
    have hpos : 0 < avg (fun x => p x ^ 2) :=
      div_pos (sum_pos (fun i _ => pow_pos (hp i) _) univ_nonempty) (by positivity)
    have hs (i) : Real.exp (2 * Real.log (p i)) = p i ^ 2 := by
      rw [two_mul,Real.exp_add,Real.exp_log (hp i),sq]
    simp only [transform,hs,one_mul,Real.exp_log hpos]
  exact ht.trans_le (Real.exp_le_exp.mpr he)

end LogRank.Signal
