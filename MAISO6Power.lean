module

public import MAISO6All
public import Mathlib.Analysis.SpecialFunctions.Pow.Asymptotics

@[expose] public section

/-! Define the local coefficient by the supremal local sublevel power.
The supremum is over witness neighborhoods that may shrink as the power
increases. Every exact fit gives a finite (real) bound on this supremum. -/
namespace MAIS.O6
noncomputable section
open MAIS.O6Noncancelling MeasureTheory Filter Metric Topology Set Module
open scoped ENNReal

theorem compare_power {a b l u : ℝ} (hl : 0 < l)
    (h : ∀ᶠ ε in 𝓝[>] (0:ℝ), l * ε^a ≤ u * ε^b) : b ≤ a := by
  by_contra! hab
  have hs := sub_pos.mpr hab
  have hc : Continuous (fun t : ℝ => u * t^(b-a)) :=
    continuous_const.mul (Real.continuous_rpow_const hs.le)
  have hp : ∀ᶠ ε in 𝓝[>] (0:ℝ), u * ε^(b-a) < l := by
    apply Eventually.filter_mono nhdsWithin_le_nhds
    exact hc.continuousAt.eventually (gt_mem_nhds (by simp [Real.zero_rpow hs.ne',hl]))
  obtain ⟨ε,he,hv,hε⟩ := (h.and (hp.and eventually_mem_nhdsWithin)).exists
  have hε' : 0 < ε := hε
  rw [Real.rpow_sub hε',←mul_div_assoc,div_lt_iff₀ (Real.rpow_pos_of_pos hε' _)] at hv
  exact hv.not_ge he

variable {p : ℕ} [NeZero p] {J : Type} [Fintype J]
  (μ : Measure (Params J p)) [μ.IsAddHaarMeasure] {x : Params J p}

def localPowers (x : Params J p) : Set ℝ :=
  {a | ∃ R : ℝ, 0 < R ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
    (μ (sublevel (ball x R) ε)).toReal ≤ C * ε^a}
def learningCoefficient (x : Params J p) : ℝ := sSup (localPowers μ x)

theorem shrink_power {b : ℝ} (h : b ∈ localPowers μ x)
    {U : Set (Params J p)} (hu : U ∈ 𝓝 x) :
    ∃ R : ℝ, 0 < R ∧ ball x R ⊆ U ∧ ∃ C : ℝ, 0 < C ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      (μ (sublevel (ball x R) ε)).toReal ≤ C * ε^b := by
  obtain ⟨r,hr,C,hC,hf⟩ := h
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp hu
  refine ⟨min r s,lt_min hr hs,(ball_subset_ball (min_le_right _ _)).trans hb,C,hC,?_⟩
  filter_upwards [hf] with ε he
  have hi : sublevel (ball x (min r s)) ε ⊆ sublevel (ball x r) ε :=
    fun _ hw => ⟨ball_subset_ball (min_le_left _ _) hw.1,hw.2⟩
  have hm : μ (sublevel (ball x r) ε) ≠ ∞ :=
    ((measure_mono (show sublevel (ball x r) ε ⊆ ball x r from fun _ h => h.1)).trans_lt
      measure_ball_lt_top).ne
  exact (ENNReal.toReal_mono hm (measure_mono hi)).trans he

theorem exact_lower_volume (hx : output x = target) {R : ℝ} (hR : 0 < R) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ ε in 𝓝[>] (0:ℝ),
      c * ε^((finrank ℝ (Params J p):ℝ)/2) ≤ (μ (sublevel (ball x R) ε)).toReal := by
  obtain ⟨K,U,hU,hL⟩ := (output_smooth.hasStrictFDerivAt (x:=x) (by simp)).exists_lipschitzOnWith
  obtain ⟨s,hs,hb⟩ := Metric.mem_nhds_iff.mp (inter_mem hU (ball_mem_nhds x hR))
  let t := (p:ℝ)⁻¹ / ((K:ℝ)+1)
  have pp : 0 < (p:ℝ) := by exact_mod_cast (NeZero.pos p)
  have ht : 0 < t := by unfold t; positivity
  have ht' : ((K:ℝ)+1)*t = (p:ℝ)⁻¹ := mul_div_cancel₀ _ (by positivity)
  let d := finrank ℝ (Params J p)
  have hp : 0 < (μ (ball 0 1)).toReal := ENNReal.toReal_pos
    (Measure.measure_pos_of_mem_nhds μ (ball_mem_nhds 0 one_pos)).ne' measure_ball_lt_top.ne
  refine ⟨(μ (ball 0 1)).toReal * t^d,mul_pos hp (pow_pos ht _),?_⟩
  have hw : ∀ᶠ ε in 𝓝[>] (0:ℝ), t * √ε < s :=
    (approach ht).eventually (Eventually.filter_mono nhdsWithin_le_nhds (gt_mem_nhds hs))
  filter_upwards [hw,eventually_mem_nhdsWithin] with ε hs' he
  have he' : 0 < ε := he
  have hi : ball x (t*√ε) ⊆ sublevel (ball x R) ε := by
    intro w hw
    have hwu := hb (ball_subset_ball hs'.le hw)
    refine ⟨hwu.2,loss_of_near he' ?_⟩
    rw [←hx]
    have hi := lipschitzOnWith_iff_norm_sub_le.mp hL hwu.1 (mem_of_mem_nhds hU)
    rw [mem_ball,dist_eq_norm] at hw
    calc
      _ ≤ _ := hi
      _ ≤ ((K:ℝ)+1)*‖w-x‖ := by gcongr; linarith
      _ < ((K:ℝ)+1)*(t*√ε) := by gcongr
      _ = _ := by rw [← mul_assoc,ht']
  have hf : μ (sublevel (ball x R) ε) ≠ ∞ :=
    ((measure_mono (show sublevel (ball x R) ε ⊆ ball x R from fun _ h => h.1)).trans_lt
      measure_ball_lt_top).ne
  refine le_trans ?_ (ENNReal.toReal_mono hf (measure_mono hi))
  rw [Measure.addHaar_ball_of_pos μ x (by positivity),ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity),mul_pow,Real.sqrt_eq_rpow,←Real.rpow_mul_natCast he'.le]
  unfold d
  rw [show (1:ℝ)/2*(finrank ℝ (Params J p):ℝ) = (finrank ℝ (Params J p):ℝ)/2 by ring]
  exact le_of_eq (by ring)

theorem exact_powers_bounded (hx : output x = target) : BddAbove (localPowers μ x) := by
  refine ⟨(finrank ℝ (Params J p):ℝ)/2,?_⟩
  rintro b ⟨R,hR,C,_,hf⟩
  obtain ⟨c,hc,hl⟩ := exact_lower_volume μ hx hR
  exact compare_power hc (hl.and hf |>.mono fun _ h => h.1.trans h.2)

#print axioms exact_powers_bounded
end
end MAIS.O6
