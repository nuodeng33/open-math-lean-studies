import O92Mixed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Basic
import Mathlib.Tactic

/-! # MAIS-O92: the all-selections Clarke inclusion
Joint generalized directional derivative; both the base and step are varied.
A smooth maximum has the expected two-gradient support bound at the tie. -/
open Set Filter Topology MeasureTheory
open scoped RealInnerProductSpace Interval

namespace O92.Death
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def slopeAt (L : E → ℝ) (d : E) (p : E × ℝ) :=
  (L (p.1 + p.2 • d) - L p.1) / p.2

def clarke (L : E → ℝ) (x : E) : Set E :=
  {w | ∀ d : E, inner ℝ w d ≤ limsup (slopeAt L d) ((𝓝 x) ×ˢ 𝓝[>] (0:ℝ))}

def Flow (L : E → ℝ) (γ : ℝ → E) :=
  ContinuousOn γ (Ici 0) ∧ ∃ v : ℝ → E,
    (∀ a b : ℝ, 0 ≤ a → a ≤ b → IntervalIntegrable v volume a b ∧
      γ b - γ a = ∫ t in a..b, v t) ∧
    ∀ᵐ t, 0 ≤ t → -v t ∈ clarke L (γ t)

variable {L f : E → ℝ} {p w : E}

private theorem shift (p d : E) :
    Tendsto (fun x : E × ℝ => x.1 + x.2 • d) ((𝓝 p) ×ˢ 𝓝[>] (0:ℝ)) (𝓝 p) := by
  have hf : Tendsto Prod.fst ((𝓝 p) ×ˢ 𝓝[>] (0:ℝ)) (𝓝 p) := tendsto_fst
  have hg : Tendsto Prod.snd ((𝓝 p) ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (0:ℝ)) :=
    tendsto_snd.mono_right nhdsWithin_le_nhds
  simpa using hf.add (hg.smul_const d)

theorem slope_limit (hf : ContDiff ℝ 2 f) (p d : E) :
    Tendsto (slopeAt f d) ((𝓝 p) ×ˢ 𝓝[>] (0:ℝ)) (𝓝 (fderiv ℝ f p d)) := by
  let F := (𝓝 p) ×ˢ 𝓝[>] (0:ℝ)
  have hj := (shift p d).prodMk_nhds (show Tendsto Prod.fst F (𝓝 p) from tendsto_fst)
  have hp : ∀ᶠ x in F, (0:ℝ) < x.2 := tendsto_snd.eventually self_mem_nhdsWithin
  refine Metric.tendsto_nhds.mpr ?_
  intro ε hε
  have hc : 0 < ε / (‖d‖+1) := by positivity
  have hs : HasStrictFDerivAt f (fderiv ℝ f p) p := hf.hasStrictFDerivAt (by norm_num)
  filter_upwards [hj.eventually (hs.isLittleO.bound hc), hp] with x hx hxp
  simp only [add_sub_cancel_left, map_smul, smul_eq_mul, norm_smul, Real.norm_eq_abs,
    abs_of_pos hxp] at hx
  rw [Real.dist_eq,slopeAt, div_sub' hxp.ne', abs_div,abs_of_pos hxp,div_lt_iff₀ hxp]
  refine hx.trans_lt ?_
  rw [← mul_assoc, mul_right_comm, mul_lt_mul_iff_left₀ hxp, div_mul_eq_mul_div,
    div_lt_iff₀ (by positivity : 0 < ‖d‖+1)]
  linarith

theorem clarke_eq (h : w ∈ clarke L p) (hf : ContDiff ℝ 2 f)
    (he : L =ᶠ[𝓝 p] f) (d : E) : inner ℝ w d = fderiv ℝ f p d := by
  have upper (e : E) : inner ℝ w e ≤ fderiv ℝ f p e := by
    refine (h e).trans_eq (Tendsto.limsup_eq ((slope_limit hf p e).congr' ?_))
    have hb : Tendsto Prod.fst ((𝓝 p) ×ˢ 𝓝[>] (0:ℝ)) (𝓝 p) := tendsto_fst
    filter_upwards [(shift p e).eventually he, hb.eventually he] with x h1 h2
    rw [slopeAt,slopeAt,h1,h2]
  apply le_antisymm (upper d)
  simpa using upper (-d)

theorem clarke_max (h : w ∈ clarke L p) (hf : ContDiff ℝ 2 f) {c : ℝ}
    (he : L =ᶠ[𝓝 p] fun y => max (f y) c) (d : E) :
    inner ℝ w d ≤ max (fderiv ℝ f p d) 0 := by
  let F := (𝓝 p) ×ˢ 𝓝[>] (0:ℝ)
  have hb : Tendsto Prod.fst F (𝓝 p) := tendsto_fst
  have hp : ∀ᶠ x in F, (0:ℝ) < x.2 := tendsto_snd.eventually self_mem_nhdsWithin
  have hbounds : ∀ᶠ x in F, min (slopeAt f d x) 0 ≤ slopeAt L d x ∧
      slopeAt L d x ≤ max (slopeAt f d x) 0 := by
    filter_upwards [(shift p d).eventually he, hb.eventually he,hp] with x h1 h2 ht
    simp only [slopeAt,h1,h2]
    rw [← zero_div x.2, min_div_div_right ht.le, max_div_div_right ht.le,
      div_le_div_iff_of_pos_right ht,div_le_div_iff_of_pos_right ht]
    constructor <;> grind
  have hl := (slope_limit hf p d).min (tendsto_const_nhds (x:=(0:ℝ)))
  have hu := (slope_limit hf p d).max (tendsto_const_nhds (x:=(0:ℝ)))
  have hl' := hl.eventually (lt_mem_nhds (sub_one_lt _))
  refine (h d).trans ((limsup_le_limsup (hbounds.mono fun _ h => h.2)
    (isCoboundedUnder_le_of_eventually_le F (x:=min (fderiv ℝ f p d) 0 - 1) ?_) hu.isBoundedUnder_le).trans_eq hu.limsup_eq)
  filter_upwards [hbounds,hl'] with x hx hx'
  exact hx'.le.trans hx.1

end
end O92.Death

