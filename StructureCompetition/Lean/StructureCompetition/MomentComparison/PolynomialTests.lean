module

public import StructureCompetition.MomentComparison.Power
public import StructureCompetition.RealProjection.Growth

/-! Polynomial rank-one inputs and semialgebraic operator tests. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric RealProjection
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {F : Type*} [NormedAddCommGroup F] [InnerProductSpace ℝ F] [FiniteDimensional ℝ F]

variable {U : Type*} [AddCommGroup U] [Module ℝ U]

lemma poly_inner {f g : U → E} (hf : PMap f) (hg : PMap g) :
    IsPoly (fun u => ⟪f u,g u⟫) :=
  (PMap.bilinear (innerₗ E) hf hg).scalar

lemma poly_norm_sq {f : U → E} (hf : PMap f) : IsPoly (fun u => ‖f u‖^2) := by
  simp_rw [← real_inner_self_eq_norm_sq]
  exact poly_inner hf hf

lemma semi_unit {f : U → E} (hf : PMap f) : Semi (fun u => ‖f u‖ = 1) :=
  ((poly_norm_sq hf).eq (IsPoly.const (1^2))).congr
    (fun _ => sq_eq_sq₀ (norm_nonneg _) zero_le_one)

lemma poly_atom : PMap (atom (E := E)) := by
  intro l
  obtain ⟨Q,rfl⟩ := traceEquiv.surjective l
  change IsPoly (fun x => observe (Q : Op E) (atom x))
  simp_rw [observe_atom]
  exact poly_inner (PMap.linear (Q : Op E).toLinearMap) PMap.id

lemma poly_action {Q : U → Sym E} {x : U → E} (hQ : PMap Q) (hx : PMap x) :
    PMap (fun u => (Q u : Op E) (x u)) := by
  let B : Sym E →ₗ[ℝ] E →ₗ[ℝ] E :=
    (ContinuousLinearMap.coeLM ℝ).domRestrict (symmetricSpace E)
  exact PMap.bilinear B hQ hx

lemma poly_observe {Q Z : U → Sym E} (hQ : PMap Q) (hZ : PMap Z) :
    IsPoly (fun u => observe (Q u : Op E) (Z u)) :=
  (PMap.bilinear tracePair hQ hZ).scalar

theorem semi_contraction : Semi (fun Q : Sym E => ‖(Q : Op E)‖ ≤ 1) := by
  have h : Semi (fun z : Sym E × E => ‖(z.1 : Op E) z.2‖^2 ≤ ‖z.2‖^2) :=
    (poly_norm_sq (poly_action PMap.fst PMap.snd)).le (poly_norm_sq PMap.snd)
  refine h.forall_vector.congr ?_
  intro Q
  rw [ContinuousLinearMap.opNorm_le_iff zero_le_one]
  simp only [one_mul,sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)]

end

end StructureCompetition.MomentComparison
