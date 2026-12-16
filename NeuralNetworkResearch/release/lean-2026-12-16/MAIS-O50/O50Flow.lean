import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

/-! # MAIS-O50: an all-selections freezing criterion
Use the integral formulation of locally absolutely continuous trajectories.
The Clarke derivative is a joint limsup over nearby base points and positive
step sizes. No ReLU derivative is assigned at the kink. -/

open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Interval

namespace O50
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeAt (L : E → ℝ) (d : E) (p : E × ℝ) :=
  (L (p.1 + p.2 • d) - L p.1) / p.2

def clarke (L : E → ℝ) (x : E) : Set E :=
  {w | ∀ d : E, inner ℝ w d ≤ limsup (slopeAt L d) ((𝓝 x) ×ˢ 𝓝[>] (0:ℝ))}

def BallEstimate (L : E → ℝ) (x : E) (r K : ℝ) :=
  ∀ y z, ‖y-x‖ < r → ‖z-x‖ < r → |L y - L z| ≤ K * ‖y-z‖

def VanishingSlope (L : E → ℝ) (x : E) :=
  ∃ C : ℝ, 0 < C ∧ ∀ r : ℝ, 0 < r → r ≤ 1 → BallEstimate L x r (C*r)

/-- Continuous representative of the integral solution of the Clarke
inclusion. The increment relation is required on every compact time interval. -/
def Flow (L : E → ℝ) (γ : ℝ → E) :=
  ContinuousOn γ (Ici 0) ∧ ∃ v : ℝ → E,
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable v volume a b ∧
      γ b - γ a = ∫ t in a..b, v t) ∧
    ∀ᵐ t, 0 ≤ t → -v t ∈ clarke L (γ t)

theorem slope_bound {L : E → ℝ} {x y w : E} {r K : ℝ}
    (hz : 0 ≤ K) (hs : BallEstimate L x r K) (hy : ‖y-x‖ < r) (hw : w ∈ clarke L y) :
    ‖w‖ ≤ K := by
  let F := (𝓝 y) ×ˢ 𝓝[>] (0:ℝ)
  have he (d : E) : ∀ᶠ p in F, |slopeAt L d p| ≤ K * ‖d‖ := by
    have hf : Tendsto Prod.fst F (𝓝 y) := tendsto_fst
    have hg : Tendsto Prod.snd F (𝓝 (0:ℝ)) := tendsto_snd.mono_right nhdsWithin_le_nhds
    have hu : Tendsto (fun p : E × ℝ => p.1+p.2 • d) F (𝓝 y) := by
      simpa using hf.add (hg.smul_const d)
    have hm : ∀ᶠ a in 𝓝 y, ‖a-x‖ < r :=
      (continuousAt_id.sub continuousAt_const).norm.eventually (gt_mem_nhds hy)
    have hp : ∀ᶠ p in F, (0:ℝ) < p.2 := tendsto_snd.eventually self_mem_nhdsWithin
    filter_upwards [hu.eventually hm, hf.eventually hm, hp] with p h1 h2 h3
    have ha := hs _ _ h1 h2
    rw [add_sub_cancel_left, norm_smul, Real.norm_eq_abs, abs_of_pos h3] at ha
    rw [slopeAt,abs_div,abs_of_pos h3,div_le_iff₀ h3]
    exact ha.trans_eq (by ring)
  by_cases h : w = 0
  · simpa [h] using hz
  have hb := he w
  have hu := hw w
  rw [real_inner_self_eq_norm_sq, sq] at hu
  exact le_of_mul_le_mul_right (hu.trans (limsup_le_of_le
    (isCoboundedUnder_le_of_eventually_le F (hb.mono fun _ h => (abs_le.mp h).1))
    (hb.mono fun _ h => (abs_le.mp h).2))) (norm_pos_iff.mpr h)

theorem frozen {L : E → ℝ} {γ : ℝ → E} (hs : VanishingSlope L (γ 0)) (hf : Flow L γ)
    {T : ℝ} (hT : 0 ≤ T) : γ T = γ 0 := by
  obtain ⟨C,hC,hL⟩ := hs
  obtain ⟨hc,v,hint,hd⟩ := hf
  let s := {t : ℝ | γ t = γ 0}
  have ht : IsClosed (s ∩ Icc 0 T) := by
    rw [inter_comm]
    exact (hc.mono Icc_subset_Ici_self).preimage_isClosed_of_isClosed isClosed_Icc isClosed_singleton
  refine ht.mem_of_ge_of_forall_exists_gt (show (0:ℝ) ∈ s from rfl) hT ?_
  rintro a ⟨ha,h0,hlt⟩
  change γ a = γ 0 at ha
  let g (t : ℝ) := ‖γ t - γ 0‖
  have hg : ContinuousOn g (Ici 0) := (hc.sub continuousOn_const).norm
  have ga : g a = 0 := by simp [g,ha]
  have hb : ∀ᶠ t in 𝓝[≥] a, g t < 1/2 :=
    (hg.continuousWithinAt h0).mono (Ici_subset_Ici.mpr h0)
      |>.eventually (gt_mem_nhds (by rw [ga]; norm_num))
  have ht' : ∀ᶠ t : ℝ in 𝓝[≥] a, 2*C*(t-a) < 1 :=
    (show Continuous (fun t : ℝ => 2*C*(t-a)) by fun_prop).continuousWithinAt.eventually
      (gt_mem_nhds (by ring_nf; norm_num))
  obtain ⟨b,hab,hb'⟩ := mem_nhdsGE_iff_exists_Icc_subset.mp
    (hb.and (ht'.and (show ∀ᶠ t in 𝓝[≥] a, t < T from
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hlt))))
  have hlast := hb' (right_mem_Icc.mpr hab.le)
  refine ⟨b, ?_, hab, hlast.2.2.le⟩
  change γ b = γ 0
  obtain ⟨c,hc',hmax⟩ := isCompact_Icc.exists_isMaxOn (nonempty_Icc.mpr hab.le)
    (hg.mono ((Icc_subset_Ici_iff hab.le).mpr h0))
  by_contra hn
  have hm : 0 < g c := (norm_sub_pos_iff.mpr hn).trans_le (hmax (right_mem_Icc.mpr hab.le))
  have hh := hL (2*g c) (by positivity) (by linarith [(hb' hc').1])
  have hvel : ∀ᵐ t, t ∈ Ι a c → ‖v t‖ ≤ C*(2*g c) := by
    rw [uIoc_of_le hc'.1]
    filter_upwards [hd] with t hd' ht''
    have hg' : g t ≤ g c := hmax (show t ∈ Icc a b from ⟨ht''.1.le,ht''.2.trans hc'.2⟩)
    simpa only [norm_neg] using slope_bound (by positivity) hh (y:=γ t)
      (show g t < 2*g c by linarith) (hd' (h0.trans ht''.1.le))
  have H := intervalIntegral.norm_integral_le_of_norm_le_const_ae hvel
  rw [← (hint a c h0 hc'.1).2, ha, abs_of_nonneg (sub_nonneg.mpr hc'.1)] at H
  have hh' : 2*C*(c-a) < 1 := (hb' hc').2.1
  change g c ≤ _ at H
  nlinarith [mul_lt_mul_of_pos_right hh' hm]

end
end O50

#print axioms O50.slope_bound
#print axioms O50.frozen
