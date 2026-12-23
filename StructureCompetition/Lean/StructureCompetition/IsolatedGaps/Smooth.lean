module

public import StructureCompetition.IsolatedGaps.PolynomialRows

/-! Smoothness and a coefficient test for directions in the derivative kernel. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module RealProjection Filter Topology
open scoped Polynomial
noncomputable section

variable {E F : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

lemma poly_smooth {f : E → ℝ} (h : IsPoly f) : ContDiff ℝ 1 f := by
  induction h with
  | const => exact contDiff_const
  | linear L => exact L.toContinuousLinearMap.contDiff
  | add _ _ ha hb => exact ha.add hb
  | mul _ _ ha hb => exact ha.mul hb

lemma decode_smooth {Y : E → ℝ[X]} (h : Rows Y) (m : Level) :
    ContDiff ℝ 1 (fun x => decode m (Y x)) :=
  (poly_smooth (h (m.degree-2))).prodMk
    (contDiff_pi.mpr (fun i => poly_smooth (decoded_tail_rows h m i)))

theorem target_smooth (l m : Level) (σ : Side) :
    ContDiff ℝ 1 (targetMap l m σ) := decode_smooth (promoted_rows l σ) m

omit [FiniteDimensional ℝ E] in
lemma along_derivative (p v : E) : HasDerivAt (fun t : ℝ => p+t • v) v 0 := by
  simpa only [one_smul] using ((hasDerivAt_id' (0:ℝ)).smul_const v).const_add p

omit [FiniteDimensional ℝ E] in
lemma null_on_line {f : E → F} {p v : E} (h : ContDiff ℝ 1 f)
    (he : fderiv ℝ f p v = 0) : HasDerivAt (fun t : ℝ => f (p+t • v)) 0 0 := by
  have hd := (h.differentiable one_ne_zero p).hasFDerivAt
  have ht := hd.comp_hasDerivAt_of_eq 0 (along_derivative p v) (by simp)
  rw [he] at ht
  exact ht

variable {l m : Level} {σ : Side} {p v : ParamSpace l}

theorem null_coefficient (hm : m.height = l.height+3)
    (h : fderiv ℝ (targetMap l m σ) p v = 0) (i : ℕ) :
    HasDerivAt (fun t : ℝ => (promoted l σ (p+t • v)).coeff i) 0 0 := by
  have hd := null_on_line (target_smooth l m σ) h
  have ht := (poly_smooth (encode_rows m 1 i)).differentiable one_ne_zero
  have hr := (ht _).hasFDerivAt.comp_hasDerivAt 0 hd
  simpa only [Function.comp_def,map_zero,target_encode hm] using hr

end

end StructureCompetition.IsolatedGaps
