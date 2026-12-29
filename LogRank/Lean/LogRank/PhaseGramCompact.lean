module

public import Mathlib.Analysis.Convex.Caratheodory
public import Mathlib.LinearAlgebra.AffineSpace.FiniteDimensional
public import Mathlib.Analysis.Complex.Basic

/-! Compactness of a convex hull by bounded finite convex combinations. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Set

variable {E : Type} [AddCommGroup E] [Module ℝ E] [TopologicalSpace E]
    [IsTopologicalAddGroup E] [ContinuousSMul ℝ E]

private def hullPart (s : Set E) (k : ℕ) : Set E :=
  (fun p : (Fin k → E) × (Fin k → ℝ) => ∑ i, p.2 i • p.1 i) ''
    ((univ.pi fun _ : Fin k => s) ×ˢ {w : Fin k → ℝ | (∀ i, 0 ≤ w i) ∧ ∑ i, w i = 1})

private theorem hullPart_compact {s : Set E} (hs : IsCompact s) (k : ℕ) :
    IsCompact (hullPart s k) := by
  unfold hullPart
  apply IsCompact.image
  · apply (isCompact_univ_pi fun _ => hs).prod
    apply (isCompact_Icc (a := (0 : Fin k → ℝ)) (b := 1)).of_isClosed_subset
    · change IsClosed ({w : Fin k → ℝ | 0 ≤ w} ∩ {w | ∑ i, w i = 1})
      exact (isClosed_le continuous_const continuous_id).inter
        (isClosed_eq (by fun_prop) continuous_const)
    · intro w hw
      exact ⟨hw.1,fun i => (Finset.single_le_sum (f := w) (fun j _ => hw.1 j)
        (Finset.mem_univ i)).trans_eq hw.2⟩
  · fun_prop

theorem compact_hull [FiniteDimensional ℝ E] {s : Set E} (hs : IsCompact s) : IsCompact (convexHull ℝ s) := by
  have he : convexHull ℝ s =
      ⋃ k ∈ Finset.range (Module.finrank ℝ E + 2), hullPart s k := by
    ext x
    simp only [Set.mem_iUnion, exists_prop]
    constructor
    · intro hx
      obtain ⟨ι, hι, z, w, hz, hi, hw, hsum, hcomb⟩ :=
        eq_pos_convex_span_of_mem_convexHull hx
      let e := (Fintype.equivFin ι).symm
      refine ⟨Fintype.card ι, Finset.mem_range.mpr ?_,
        ⟨(z ∘ e,w ∘ e), ⟨?_, ?_⟩, ?_⟩⟩
      · have hb := hi.card_le_finrank_succ
        have hl := (vectorSpan ℝ (Set.range z)).finrank_le
        omega
      · intro i _
        exact hz ⟨e i,rfl⟩
      · exact ⟨fun i => (hw (e i)).le, (e.sum_comp w).trans hsum⟩
      · exact (e.sum_comp (fun i => w i • z i)).trans hcomb
    · rintro ⟨k, _, ⟨⟨z,w⟩, ⟨hz,hw⟩, rfl⟩⟩
      exact mem_convexHull_of_exists_fintype w z hw.1 hw.2
        (fun i => hz i (mem_univ _)) rfl
  rw [he]
  exact (Finset.range _).finite_toSet.isCompact_biUnion fun k _ => hullPart_compact hs k

end LogRank.PhaseGram
