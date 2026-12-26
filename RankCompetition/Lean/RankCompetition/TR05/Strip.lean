import NLA.TR06.WeightedArea
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Mathlib.Tactic

/-! One narrow box forces an arbitrarily large lower bound. -/

set_option autoImplicit false
noncomputable section
open Set Filter MeasureTheory
open scoped ENNReal Topology
namespace RankCompetition.TR05

variable {ι : Type*} [Fintype ι]

theorem strip_volume (x : EuclideanSpace ℝ ι) (i : ι) {U : Set (EuclideanSpace ℝ ι)}
    (hx : U ∈ 𝓝 x) (hz : x i = 0) :
    ∃ (δ c : ℝ), 0 < δ ∧ 0 < c ∧ ∀ ε : ℝ, 0 < ε → ε ≤ δ →
      ∃ S : Set (EuclideanSpace ℝ ι), MeasurableSet S ∧
        volume S = ENNReal.ofReal (ε*c) ∧ ∀ y ∈ S, y ∈ U ∧ 0 < y i ∧ y i < ε := by
  classical
  have he : Continuous (WithLp.toLp 2 : (ι → ℝ) → EuclideanSpace ℝ ι) :=
    PiLp.continuous_toLp 2 _
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (he.continuousAt (x:=x.ofLp) hx)
  let s := Finset.univ.erase i
  refine ⟨δ,δ^s.card,hδ,by positivity,?_⟩
  intro ε hε hεδ
  let a (k : ι) := Ioo (x k) (x k + if k=i then ε else δ)
  have hm : MeasurableSet (univ.pi a) := MeasurableSet.univ_pi fun _ => measurableSet_Ioo
  refine ⟨WithLp.ofLp ⁻¹' univ.pi a, (PiLp.volume_preserving_ofLp ι).measurable hm, ?_, ?_⟩
  · rw [(PiLp.volume_preserving_ofLp ι).measure_preimage hm.nullMeasurableSet,
      volume_pi_pi,←Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
    have hh : (∏ k ∈ s, volume (a k)) = ENNReal.ofReal (δ^s.card) := by
      calc
        _ = ∏ _k ∈ s, ENNReal.ofReal δ := by
          refine Finset.prod_congr rfl ?_
          intro k hk
          simp [a,(Finset.mem_erase.mp hk).1,Real.volume_Ioo]
        _ = _ := by rw [Finset.prod_const,ENNReal.ofReal_pow hδ.le]
    rw [show Finset.univ.erase i = s from rfl,hh,ENNReal.ofReal_mul hε.le]
    simp [a,Real.volume_Ioo]
  · intro y hy
    have h (k : ι) : y k ∈ a k := hy k (mem_univ k)
    have h0 : 0 < y i ∧ y i < ε := by simpa [a,hz] using h i
    refine ⟨hb (show y.ofLp ∈ Metric.ball x.ofLp δ from ?_),h0⟩
    rw [Metric.mem_ball,dist_pi_lt_iff hδ]
    intro k
    obtain ⟨h1,h2⟩ := h k
    rw [Real.dist_eq,abs_of_pos (sub_pos.mpr h1)]
    change y k < x k + (if k=i then ε else δ) at h2
    split at h2 <;> linarith

theorem strip_divergence (x : EuclideanSpace ℝ ι) (i : ι) {U : Set (EuclideanSpace ℝ ι)}
    (hx : U ∈ 𝓝 x) (hz : x i = 0) (g : EuclideanSpace ℝ ι → ℝ≥0∞)
    {c : ℝ} (hc : 0 < c)
    (hg : ∀ᵐ y ∂volume, y ∈ U → 0 < y i → ENNReal.ofReal (c / y i ^ 2) ≤ g y) :
    (∫⁻ y, g y) = ⊤ := by
  obtain ⟨δ,w,hδ,hw,h⟩ := strip_volume x i hx hz
  let I := ∫⁻ y, g y
  change I = ⊤
  by_contra hi
  let ε := min δ (c*w/(I.toReal+1))
  have hε : 0 < ε := by unfold ε; positivity
  obtain ⟨S,hs,hvol,hsub⟩ := h ε hε (min_le_left ..)
  have he : ENNReal.ofReal (c / ε^2) * volume S ≤ I := by
    rw [← setLIntegral_const]
    refine le_trans (b := ∫⁻ y in S, g y) (lintegral_mono_ae ?_) (setLIntegral_le_lintegral _ _)
    filter_upwards [ae_restrict_of_ae hg,ae_restrict_mem hs] with y hy hys
    obtain ⟨hu,ha,hb⟩ := hsub y hys
    exact (ENNReal.ofReal_le_ofReal
      (div_le_div_of_nonneg_left hc.le (by positivity) (by gcongr))).trans (hy hu ha)
  rw [hvol,←ENNReal.ofReal_mul (by positivity),ENNReal.ofReal_le_iff_le_toReal hi] at he
  have hle := (le_div_iff₀ (by positivity : 0 < I.toReal+1)).mp
    (show ε ≤ c*w/(I.toReal+1) from min_le_right ..)
  have h₁ : c*w ≤ I.toReal*ε := by
    rw [show c / ε^2 * (ε*w) = c*w/ε by field_simp] at he
    exact (div_le_iff₀ hε).mp he
  linarith

end RankCompetition.TR05
