module

public import StructureCompetition.RealProjection.Coordinates
public import Mathlib.Analysis.Normed.Module.FiniteDimension

/-! Signs of polynomial families with varying real parameters. -/
@[expose] public section
namespace StructureCompetition.SemiGeometry
open RealProjection Set Filter Topology Polynomial
open scoped Polynomial Classical
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

lemma poly_continuous {f : E → ℝ} (h : IsPoly f) : Continuous f := by
  induction h with
  | const c => exact continuous_const
  | linear l => exact l.continuous_of_finiteDimensional
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

abbrev Param (E : Type*) [AddCommGroup E] [Module ℝ E] := (PolyRing E)[X]

omit [FiniteDimensional ℝ E] in
lemma poly_value (p : Param E) : IsPoly (fun z : E × ℝ => value (point z.1) z.2 p) := by
  induction p using Polynomial.induction_on' with
  | add p q hp hq =>
    simp only [value,Polynomial.map_add,eval_add]
    exact hp.add hq
  | monomial i f =>
    simp only [value,Polynomial.map_monomial,eval_monomial]
    exact (IsPoly.comp (f := f.val) f.property PMap.fst).mul (PMap.snd.scalar.pow i)

lemma value_joint (p : Param E) : Continuous (fun z : E × ℝ => value (point z.1) z.2 p) :=
  poly_continuous (poly_value p)

lemma value_fixed (p : Param E) (t : ℝ) : Continuous (fun x : E => value (point x) t p) :=
  (value_joint p).comp (continuous_id.prodMk continuous_const)

lemma sign_near {X : Type*} [TopologicalSpace X] {f : X → ℝ} {x : X}
    (hc : Continuous f) (h : f x ≠ 0) : ∀ᶠ y in 𝓝 x, SameSign (f x) (f y) := by
  rcases h.lt_or_gt with hn|hp
  · exact (hc.continuousAt.eventually (gt_mem_nhds hn)).mono fun _ hy => SameSign.strict_neg hn hy
  exact (hc.continuousAt.eventually (lt_mem_nhds hp)).mono fun _ hy => SameSign.strict_pos hp hy

omit [FiniteDimensional ℝ E] in
lemma same_semi {f : E → ℝ} (hf : IsPoly f) (c : ℝ) :
    Semi (fun x => SameSign c (f x)) :=
  ((Semi.const (0 < c)).iff hf.positive).and
    ((Semi.const (c < 0)).iff (hf.lt (IsPoly.const 0)))

end

end StructureCompetition.SemiGeometry
