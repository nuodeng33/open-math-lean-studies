module

public import RankCompetition.TR05.GrowthRank
public import Mathlib.Analysis.Calculus.ContDiff.FiniteDimension
public import Mathlib.Analysis.Calculus.ContDiff.Operations
public import Mathlib.Analysis.Normed.Operator.BoundedLinearMaps

/-!
Trivialize a moving column space on the open set of maximal rank.
The same linear projection is injective on all nearby images.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Confluence

variable {X D V : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
  [NormedAddCommGroup D] [NormedSpace ℝ D] [NormedAddCommGroup V] [NormedSpace ℝ V]

variable [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V]

theorem poly_smooth {f : X → ℝ} (hf : IsPoly f) : ContDiff ℝ 1 f := by
  induction hf with
  | const => exact contDiff_const
  | linear L => exact L.toContinuousLinearMap.contDiff
  | add _ _ hx hy => exact hx.add hy
  | mul _ _ hx hy => exact hx.mul hy

theorem pmap_smooth {f : X → V} (hf : PMap f) : ContDiff ℝ 1 f := by
  let b := finBasis ℝ V
  have e : f = fun x => ∑ i, b.coord i (f x) • b i :=
    funext fun x => (b.sum_repr (f x)).symm
  rw [e]
  exact ContDiff.sum (f:=fun i x => b.coord i (f x) • b i) fun i _ => (poly_smooth (hf (b.coord i))).smul contDiff_const

theorem op_smooth {B : X → D →ₗ[ℝ] V} (hb : ∀ u, PMap (fun x => B x u)) :
    ContDiff ℝ 1 (fun x => (B x).toContinuousLinearMap) :=
  contDiff_clm_apply_iff.mpr fun u => pmap_smooth (hb u)

def Split (B : X → D →ₗ[ℝ] V) (Q : Submodule ℝ V)
    (π : V →L[ℝ] Q) (L : X → V →L[ℝ] D) (x : X) : Prop :=
  ContDiffAt ℝ 1 L x ∧
  (∀ v, π (B x (L x v)) = π v) ∧
  ∀ v ∈ (B x).range, π v = 0 → v = 0

omit [FiniteDimensional ℝ X] [FiniteDimensional ℝ D] [FiniteDimensional ℝ V] in
theorem Split.retract {B : X → D →ₗ[ℝ] V} {Q : Submodule ℝ V}
    {π : V →L[ℝ] Q} {L : X → V →L[ℝ] D} {x : X} (h : Split B Q π L x)
    {v : V} (hv : v ∈ (B x).range) : B x (L x v) = v := by
  apply sub_eq_zero.mp
  exact h.2.2 _ (Submodule.sub_mem _ (LinearMap.mem_range_self _ _) hv)
    (by rw [map_sub,h.2.1,sub_self])

set_option maxHeartbeats 600000 in
theorem split_near {B : X → D →ₗ[ℝ] V} (hb : ∀ u, PMap (fun x => B x u))
    {z : X} (hz : Group.Growth.Maximal B z) :
    ∃ (Q : Submodule ℝ V) (π : V →L[ℝ] Q) (L : X → V →L[ℝ] D),
      ∀ᶠ x in 𝓝 z, Split B Q π L x := by
  let Q := (B z).range
  let _ : CompleteSpace Q := FiniteDimensional.completeSpace ℝ Q
  obtain ⟨s,hs⟩ := (B z).rangeRestrict.exists_rightInverse_of_surjective
    (B z).range_rangeRestrict
  obtain ⟨p,hp⟩ := Q.subtype.exists_leftInverse_of_injective
    (LinearMap.ker_eq_bot.mpr Q.subtype_injective)
  let π := p.toContinuousLinearMap
  let σ := s.toContinuousLinearMap
  let A (x : X) : Q →L[ℝ] Q := π.comp ((B x).toContinuousLinearMap.comp σ)
  have ha : ContDiff ℝ 1 A := contDiff_const.clm_comp ((op_smooth hb).clm_comp contDiff_const)
  have ho : (A z).IsInvertible := by
    refine ⟨ContinuousLinearEquiv.refl ℝ Q,?_⟩
    apply ContinuousLinearMap.ext
    intro w
    change w = p (Q.subtype (((B z).rangeRestrict.comp s) w))
    rw [hs]
    exact (LinearMap.congr_fun hp w).symm
  let L (x : X) := σ.comp ((A x).inverse.comp π)
  refine ⟨Q,π,L,?_⟩
  filter_upwards [ha.continuous.continuousAt.eventually ho.eventually_nhds] with x hx
  have hi : ∀ w, A x ((A x).inverse w) = w := fun w =>
    ((hx.inverse_apply_eq).mp (rfl : (A x).inverse w = _)).symm
  refine ⟨contDiffAt_const.clm_comp
    ((hx.contDiffAt_map_inverse.comp x ha.contDiffAt).clm_comp contDiffAt_const),
    fun v => hi (π v),?_⟩
  let ρ := π.toLinearMap.comp (B x).range.subtype
  have hr : ρ.range = ⊤ := by
    apply LinearMap.range_eq_top.mpr
    intro w
    exact ⟨⟨B x (σ ((A x).inverse w)),LinearMap.mem_range_self _ _⟩,hi w⟩
  have hf := ρ.finrank_range_add_finrank_ker
  rw [hr,finrank_top] at hf
  have hm : finrank ℝ (B x).range ≤ finrank ℝ Q := hz x
  have hk : ρ.ker = ⊥ := Submodule.finrank_eq_zero.mp (by omega)
  intro v hv e
  have hv' : (⟨v,hv⟩ : (B x).range) = 0 := LinearMap.ker_eq_bot'.mp hk _ e
  exact congrArg Subtype.val hv'

end RankCompetition.TR05.Confluence
