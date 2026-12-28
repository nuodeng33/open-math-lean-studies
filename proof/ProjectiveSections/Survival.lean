module

public import ProjectiveSections.Axes

@[expose] public section
namespace MultiplicationBudget.ProjectiveSections
open CutRanks Variations Specialization Submodule
noncomputable section

open Module IsLocalRing

variable {K σ : Type} [Field K] [CharZero K] {S : Directions K}
  {v : σ → K} {O B : ValuationSubring K} {H : Finset K} {z : K}

def atPoint {t : K} (p : Point (forms O S v) (nullIdeal O S) B t) (i : σ) :=
  red B (v i/t) (p.into _ (subset_span (Set.mem_range_self i)))

lemma surviving [Fintype σ] [DecidableEq K] [CharZero (ResidueField B)]
    (h : Minimal (forms O S v) (nullIdeal O S) H) (hz : z ∈ H)
    (q : Point (forms O S v) (nullIdeal O S) B z)
    (ind : Independent q.above (fun i : ↥(H.erase z) =>
        red B (i.val/z) (q.into _ (h.inside _ (Finset.mem_of_mem_erase i.property)))))
    {t : K} (p : Point (forms O S v) (nullIdeal O S) B t) :
    variation S v ≤ variation (relative p.above) (atPoint p) + 1 := by
  let y := fun i : ↥(H.erase z) =>
    red B (i.val/z) (q.into _ (h.inside _ (Finset.mem_of_mem_erase i.property)))
  have full : variation (relative p.above) y = (H.erase z).card := by
    rw [←Fintype.card_coe]
    exact full_rank (flexible q.above ind)
  have le : variation (relative p.above) y ≤ variation (relative p.above) (atPoint p) := by
    refine image_le (relative p.above) (axes (atPoint p)) (axes y) ?_
    exact fun d hd eq => funext fun i => compare_ratios q p hd (congrFun eq)
      (h.inside _ (Finset.mem_of_mem_erase i.property))
  rw [full,Finset.card_erase_of_mem hz] at le
  have hi := h.toCover.rank
  omega

/-- A projective specialization loses at most the common scalar
degree of freedom in the rank of the coordinate differentials. -/
theorem survive [Fintype σ] (rational : Rational O) (S : Directions K)
    (nz : ∃ i, v i ≠ 0) :
    ∃ (B : ValuationSubring K) (e : Above O S B) (rat : Rational B),
      let _ := rat.characteristic
      ∀ (t : K) (p : Point (forms O S v) (nullIdeal O S) B t),
      variation S v ≤ variation (relative e) (atPoint p) + 1 := by
  classical
  have := maximal O S
  have := rational.infinite S
  obtain ⟨H,h⟩ := minimal v (nullIdeal O S) rfl
  obtain ⟨z,hz,good⟩ := h.toCover.live (x := v) rfl (local_base O S) nz
  obtain ⟨B,q,ind⟩ := h.independent hz good
  have rat := rational.preserve q.above
  have := rat.characteristic
  exact ⟨B,q.above,rat,fun _ p => surviving h hz q ind p⟩

end
end MultiplicationBudget.ProjectiveSections
