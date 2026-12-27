module

public import LogRank.MoveLaw
public import LogRank.SignalTransform

/-! The divergence of an ambient change is bounded by one quarter
of the original charge. This avoids any fixed cost for selecting
the support of the new law. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    [Nonempty X] [Nonempty Y] [Nonempty I] [Nonempty J]
    {p u : X → ℝ} {q v : Y → ℝ} {a w : I → ℝ} {c z : J → ℝ}
    {l : I → X} {r : J → Y} {f : X → Y → Bool} {b : Bool} {H L R : ℕ}

theorem mean_log_le (h : ∀ i, 0 < p i) (hu : Law u)
    {g : X → ℝ} (hg : ∀ i, 0 < g i) :
    mean u (Real.log ∘ g) ≤ mean p g - 1 + relative u p := by
  apply (transform_le_iff h (Real.log ∘ g) _).mp _ _ hu
  have hx : 0 < mean p g :=
    div_pos (sum_pos (fun i _ => mul_pos (h i) (hg i)) univ_nonempty) (by positivity)
  simp only [transform,Function.comp_apply,Real.exp_log (hg _)]
  exact Real.log_le_sub_one_of_pos hx

omit [Nonempty X] in
theorem mean_fee (h : ∀ i, 0 < p i) (k : ∀ i, 0 < u i) :
    mean u (Real.log ∘ (u / p)) = relative u p := by
  simp only [mean,avg,Function.comp_apply,Pi.div_apply,
    Real.log_div (k _).ne' (h _).ne',mul_sub,sum_sub_distrib,sub_div,relative,div]

theorem mean_barrier (hp : Law p) (g : X → ℝ) :
    mean p (fun i => g i - 1 - Real.log (g i)) =
      mean p g - 1 - mean p (Real.log ∘ g) := by
  simp only [mean,avg,mul_sub,mul_one,sum_sub_distrib,hp.total,sub_div,
    div_self (by positivity : (Fintype.card X:ℝ) ≠ 0),Function.comp_apply]

theorem Lifted.move_relative (e : Lifted l a p) (hw : Law w) :
    4 * relative (move l p a w) p ≤ relative w a := by
  let u := move l p a w
  let g := u / p
  have hg (i : X) : 0 < g i := div_pos (e.move_pos hw _) (e.target _)
  have hn i : 0 ≤ g i - 1 - Real.log (g i) :=
    sub_nonneg.mpr (Real.log_le_sub_one_of_pos (hg _))
  have hm := mean_move l p a w (Real.log ∘ g)
  have ht := e.control _ hn
  change mean a (fun i => (g ∘ l) i - 1 - Real.log ((g ∘ l) i)) ≤ _ at ht
  have hk : mean p g = 1 := likelihood_mean e.target (e.move_law hw)
  rw [mean_barrier e.small,mean_barrier e.full,hk] at ht
  have he := mean_nonneg e.full hn
  rw [mean_barrier e.full,hk] at he
  have ha := mean_log_le e.source hw (g := g ∘ l) (fun i => hg (l i))
  have hc : mean u (Real.log ∘ g) = relative u p :=
    mean_fee e.target (e.move_pos hw)
  rw [hc] at hm
  change 4 * relative u p ≤ _
  simp only [Function.comp_assoc] at hm
  linarith only [hm,ht,he,ha]

end LogRank.Signal
