module

public import StructureCompetition.PencilSelection.FirstWeights

/-!
# A thin semialgebraic image on the monomial box

PENCIL-SELECTION.md §4. The inverse on the open parameter box is
single valued. This alone transfers empty interior of a polynomial
zero set from the source to the target.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open RealProjection MeasureTheory

def exceptionalSeeds (L : SeedVector → ℝ) : Set SeedVector :=
  {y | ∃ z ∈ Metric.ball seedCenter jetRadius, L z = 0 ∧ seedMap z = y}

theorem semi_seed_ball : Semi (fun z : SeedVector => z ∈ Metric.ball seedCenter jetRadius) := by
  have ht (i : Fin 43) : IsPoly (fun z : SeedVector => z i-seedCenter i) :=
    (PMap.proj i).scalar.sub (.const _)
  have hm (i : Fin 43) : Semi (fun z : SeedVector =>
      -jetRadius < z i-seedCenter i ∧ z i-seedCenter i < jetRadius) :=
    ((IsPoly.const _).lt (ht i)).and ((ht i).lt (.const _))
  refine (Semi.all_finite (p := fun i z =>
    -jetRadius < z i-seedCenter i ∧ z i-seedCenter i < jetRadius) hm).congr ?_
  intro z
  simp only [Metric.mem_ball,dist_eq_norm,pi_norm_lt_iff jetRadius_pos,Pi.sub_apply,
    Real.norm_eq_abs,abs_lt]

theorem seedMap_poly : PMap seedMap :=
  polynomial_array fun i => ((show seedGood jetSeed from jetSeed_ok).map i).poly

variable {L : SeedVector → ℝ}

theorem semi_exceptionalSeeds (h : IsPoly L) : Semi (fun x => x ∈ exceptionalSeeds L) := by
  have he (j : Fin 43) : Semi (fun z : SeedVector × SeedVector => seedMap z.2 j = z.1 j) :=
    (((PMap.proj j).comp (seedMap_poly.comp PMap.snd)).scalar).eq
      (((PMap.proj j).comp PMap.fst).scalar)
  have ht := Semi.all_finite
    (p := fun j (z : SeedVector × SeedVector) => seedMap z.2 j = z.1 j) he
  have hm := ((semi_seed_ball.preimage PMap.snd).and ((h.zero.preimage PMap.snd).and ht)).exists_vector
  refine hm.congr fun x => ?_
  simp only [exceptionalSeeds,Set.mem_ofPred_eq,funext_iff]

theorem exceptionalSeeds_thin (h : IsPoly L) (hn : ∃ z, L z ≠ 0) :
    interior (exceptionalSeeds L) = ∅ := by
  obtain ⟨v,hv⟩ := hn
  apply Set.eq_empty_of_forall_notMem
  intro y hy
  obtain ⟨z,hz,_,rfl⟩ := interior_subset hy
  have ht : ∀ᶠ x in 𝓝 z, x ∈ Metric.ball seedCenter jetRadius ∧ seedMap x ∈ exceptionalSeeds L :=
    Eventually.and (Metric.isOpen_ball.mem_nhds hz)
      (seed_analytic.continuous.continuousAt (mem_interior_iff_mem_nhds.mp hy))
  obtain ⟨x,hx,hu,w,hw,hl,he⟩ :=
    (Measure.dense_of_ae (polynomial_ae_ne volume h hv)).inter_nhds_nonempty ht
  have hh : w=x := (seedSolve_left hw).symm.trans
    ((congrArg seedSolve he).trans (seedSolve_left hu))
  exact hx (hh ▸ hl)

theorem first_target_exception :
    ∃ g : SeedVector → ℝ, IsPoly g ∧ (∀ᵐ y ∂volume, g y ≠ 0) ∧
      ∀ z ∈ Metric.ball seedCenter jetRadius,
        fiveRows (seedF z) ∈ closure fiveImage → g (seedMap z) = 0 := by
  obtain ⟨L,hL,hn,hr⟩ := first_exception first_dominant
  obtain ⟨g,hg,ha,he⟩ := thin_zero volume (semi_exceptionalSeeds hL)
    (exceptionalSeeds_thin hL hn)
  exact ⟨g,hg,ha,fun z hz h => he _ (subset_closure ⟨z,hz,hr z h,rfl⟩)⟩

end
end StructureCompetition.PencilSelection
