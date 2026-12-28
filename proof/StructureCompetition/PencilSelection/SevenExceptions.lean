module

public import StructureCompetition.PencilSelection.ThinPolynomial

/-!
# Exceptional outputs form a subset of a proper algebraic set

PAIR-OBSTRUCTION.md §6 and SEVEN-COMPETITION.md §1. Work before
closure on the difference of the two semialgebraic images. The
closed exception is conic and the polynomial cover is in 45 variables.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

open MeasureTheory RealProjection

def missedSeven : Set Target44 := allTargets \ guardedTargets

def badSeven : Set Target44 := closure missedSeven

theorem independent_guarded {x : Target44} (hx : x ∈ allTargets)
    (hi : AlgebraicIndependent ℚ (targetData x)) : x ∈ closure guardedTargets := by
  obtain ⟨p,hd,⟨V,hV,hp⟩,he⟩ := hx
  have ht : targetPoly x = p := by
    rw [targetPoly,← he,unpack_coefficients (hd.trans_le (by decide : 44 ≤ 64))]
  have hg : (Subtype.val : Target44 → Ambient) '' guardedTargets = guardedImage :=
    Set.image_preimage_eq_of_subset guarded_subspace
  unfold targetData at hi
  rw [ht] at hi
  rw [closure_subtype,hg,← marked_guarded_equal]
  change x.val ∈ closure markedImage
  rw [← he]
  exact independent_seven V p hV hp hd hi

theorem missed_thin : interior missedSeven = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,hy,hi⟩ := ((mem_closure_iff_frequently.mp
    (Measure.dense_of_ae independent_ae x)).and_eventually
      (isOpen_interior.mem_nhds hx)).exists
  have hg := independent_guarded (interior_subset hi).1 hy
  obtain ⟨z,hz,ht⟩ := ((mem_closure_iff_frequently.mp hg).and_eventually
    (mem_interior_iff_mem_nhds.mp hi)).exists
  exact ht.2 hz

theorem bad_polynomial :
    ∃ f : Target44 → ℝ, IsPoly f ∧ (∀ᵐ x ∂volume, f x ≠ 0) ∧ ∀ x ∈ badSeven, f x = 0 :=
  thin_zero volume (semi_allTargets.and semi_guarded_targets.neg) missed_thin

theorem bad_null : (volume : Measure Target44) badSeven = 0 := by
  obtain ⟨_,_,ha,he⟩ := bad_polynomial
  apply measure_mono_null _ (ae_iff.mp ha)
  intro x hx hn
  exact hn (he _ hx)

theorem bad_closed : IsClosed badSeven := isClosed_closure

theorem bad_smul {x : Target44} {a : ℝ} (hx : x ∈ badSeven) (ha : a ≠ 0) :
    a • x ∈ badSeven := by
  apply map_mem_closure (show Continuous (fun y : Target44 => a • y) by fun_prop) hx
  intro y hy
  refine ⟨allSeven_smul (x := y.val) hy.1 ha,fun hg => ?_⟩
  have hh : a⁻¹ • (a • y) ∈ guardedTargets :=
    guarded_smul (x := (a • y).val) hg (inv_ne_zero ha)
  exact hy.2 (by rwa [inv_smul_smul₀ ha] at hh)

theorem covered_seven : closure allTargets ⊆ closure guardedTargets ∪ badSeven := by
  apply closure_minimal _ (isClosed_closure.union bad_closed)
  intro x hx
  by_cases hg : x ∈ guardedTargets
  · exact Or.inl (subset_closure hg)
  exact Or.inr (subset_closure (s := missedSeven) ⟨hx,hg⟩)

end
end StructureCompetition.PencilSelection
