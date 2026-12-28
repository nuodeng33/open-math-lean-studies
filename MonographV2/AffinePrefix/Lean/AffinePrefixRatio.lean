import AffinePrefixDiscriminant
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Topology.Order.IntermediateValue
namespace StructureCompetition.PrefixFamilies
open Set Filter Topology
noncomputable section
def qNorm (c d s u : ℝ) := 10*s^2+c*s*u+d*u^2
def nNorm (c e f s u : ℝ) := -40*s^3-6*c*s^2*u+e*s*u^2+f*u^3
def realRatio (c d e f x : ℝ) := discCubic c e f x/(discQuad c d x*Real.sqrt (discQuad c d x))
def normRatio (c d e f s u : ℝ) := nNorm c e f s u/(qNorm c d s u*Real.sqrt (qNorm c d s u))
theorem qNorm_scale (c d s u : ℝ) (hu : u≠0) :
    qNorm c d s u=u^2*discQuad c d (s/u) := by
  unfold qNorm discQuad
  field_simp
theorem nNorm_scale (c e f s u : ℝ) (hu : u≠0) :
    nNorm c e f s u=u^3*discCubic c e f (s/u) := by
  unfold nNorm discCubic
  field_simp
theorem normRatio_scale (c d e f s u : ℝ) (hu : 0 < u)
    (h : 0 < discQuad c d (s/u)) :
    normRatio c d e f s u=realRatio c d e f (s/u) := by
  rw [normRatio,realRatio,qNorm_scale c d s u hu.ne',nNorm_scale c e f s u hu.ne',
    Real.sqrt_mul (sq_nonneg u),Real.sqrt_sq_eq_abs,abs_of_pos hu]
  have hg : discQuad c d (s/u)≠0 := h.ne'
  have hsq : Real.sqrt (discQuad c d (s/u))≠0 := (Real.sqrt_pos.mpr h).ne'
  field_simp
theorem ratio_at_zero_pos (c d e f : ℝ) :
    normRatio c d e f 1 0 = -40/(10*Real.sqrt 10) := by
  norm_num [normRatio,nNorm,qNorm]
theorem ratio_at_zero_neg (c d e f : ℝ) :
    normRatio c d e f (-1) 0 = 40/(10*Real.sqrt 10) := by
  norm_num [normRatio,nNorm,qNorm]
theorem ratio_bound (r : ℝ) (hr : r^2 < 8/5) :
    -40/(10*Real.sqrt 10)<r ∧ r<40/(10*Real.sqrt 10) := by
  let k := 40/(10*Real.sqrt 10)
  have kp : 0<k := by dsimp [k];positivity
  have ks : k^2=8/5 := by
    dsimp [k]
    have hs : Real.sqrt 10≠0 := (Real.sqrt_pos.mpr (by norm_num)).ne'
    field_simp
    nlinarith only [Real.sq_sqrt (show (0:ℝ)≤10 by norm_num)]
  have h1 : -k<r := by
    by_contra! hh
    have q : k≤-r := by linarith
    have s := mul_le_mul q q kp.le (by linarith : 0≤-r)
    nlinarith only [s,ks,hr]
  have h2 : r<k := by
    by_contra! hh
    have s := mul_le_mul hh hh kp.le (by linarith : 0≤r)
    nlinarith only [s,ks,hr]
  exact ⟨by simpa [k, neg_div] using h1, h2⟩
theorem normRatio_cont_at_zero (c d e f s : ℝ) (hs : s=1 ∨ s = -1) :
    ContinuousAt (normRatio c d e f s) 0 := by
  have cq : Continuous (qNorm c d s) := by unfold qNorm;fun_prop
  have cn : Continuous (nNorm c e f s) := by unfold nNorm;fun_prop
  have hh : (qNorm c d s 0*Real.sqrt (qNorm c d s 0))≠0 := by
    rcases hs with e|e <;> rw [e] <;> norm_num [qNorm,Real.sqrt_ne_zero']
  exact cn.continuousAt.div (cq.mul (Real.continuous_sqrt.comp cq)).continuousAt hh
theorem realRatio_range (c d e f r : ℝ) (hg : ∀ x, 0 < discQuad c d x) (hr : r^2 < 8/5) :
    ∃ x, realRatio c d e f x=r := by
  obtain ⟨hlo,hhi⟩ := ratio_bound r hr
  have hplus : ∀ᶠ u in 𝓝 (0:ℝ), normRatio c d e f 1 u<r := by
    have h := normRatio_cont_at_zero c d e f 1 (Or.inl rfl)
    exact h.eventually (gt_mem_nhds (by rw [ratio_at_zero_pos]; exact hlo))
  have hminus : ∀ᶠ u in 𝓝 (0:ℝ), r<normRatio c d e f (-1) u := by
    have h := normRatio_cont_at_zero c d e f (-1) (Or.inr rfl)
    exact h.eventually (lt_mem_nhds (by rw [ratio_at_zero_neg];exact hhi))
  obtain ⟨δ,hδ,hboth⟩ := Metric.eventually_nhds_iff.mp (hplus.and hminus)
  let u := δ/2
  have hu : 0<u := by dsimp [u];linarith
  have hu' : dist u 0<δ := by rw [Real.dist_eq,sub_zero,abs_of_pos hu];dsimp [u];linarith
  obtain ⟨hR,hL⟩ := hboth hu'
  rw [normRatio_scale _ _ _ _ _ _ hu (hg _)] at hR hL
  have horder : (-1:ℝ)/u≤1/u := div_le_div_of_nonneg_right (by norm_num) hu.le
  have cg : Continuous (discQuad c d) := by unfold discQuad;fun_prop
  have cn : Continuous (discCubic c e f) := by unfold discCubic;fun_prop
  have cr : Continuous (realRatio c d e f) :=
    cn.div (cg.mul (Real.continuous_sqrt.comp cg)) (fun x=>mul_ne_zero (hg x).ne' (Real.sqrt_pos.mpr (hg x)).ne')
  obtain ⟨x,_,hx⟩ := intermediate_value_Icc' horder cr.continuousOn ⟨hR.le,hL.le⟩
  exact ⟨x,hx⟩
#print axioms realRatio_range
end
end StructureCompetition.PrefixFamilies
