module

public import StructureCompetition.SevenMarks.Repeated

/-!
# Summing fiber bounds with a separate projective term

SEVEN-MARK-BOUND-CHECK.md §1. A finite list of markings is split
into the point at infinity and fibers indexed by the distinct real
roots of a polynomial. The roots may have arbitrary multiplicities.
-/

@[expose] public section
namespace StructureCompetition.SevenMarks
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open StructureCompetition.SignedGluing
open scoped Polynomial
noncomputable section

open scoped Classical

variable {S : Finset Marking} {y : Curve} {T : Finset ℝ} {p : ℝ[X]}

theorem layer_sum (h : ∀ t : ℝ, (layer S (some t)).Nonempty → t ∈ T) :
    S.card = (layer S none).card + ∑ t ∈ T, (layer S (some t)).card := by
  let V := insert none (T.image some)
  have he : S.filter (fun m => m.1 ∈ V) = S := by
    apply Finset.filter_eq_self.mpr
    rintro ⟨_|t,z⟩ hz
    · exact Finset.mem_insert_self _ _
    exact Finset.mem_insert_of_mem (Finset.mem_image.mpr
      ⟨t,h t ⟨_,Finset.mem_filter.mpr ⟨hz,rfl⟩⟩,rfl⟩)
  have hf := Finset.sum_card_fiberwise_eq_card_filter S V Prod.fst
  rw [he] at hf
  rw [← hf]
  unfold V
  rw [Finset.sum_insert (by simp),Finset.sum_image (Option.some_injective ℝ).injOn]
  rfl

theorem weighted_layers (p : ℝ[X])
    (h : ∀ t, (layer S (some t)).card ≤ rootMultiplicity t p) :
    S.card ≤ (layer S none).card + p.natDegree := by
  have he (t : ℝ) (ht : (layer S (some t)).Nonempty) : t ∈ p.roots.toFinset := by
    have hm := lt_of_lt_of_le (Finset.card_pos.mpr ht) (h t)
    rw [← count_roots] at hm
    exact Multiset.mem_toFinset.mpr (Multiset.count_pos.mp hm)
  rw [layer_sum he]
  have hh (t : ℝ) : (layer S (some t)).card ≤ p.roots.count t := by
    rw [count_roots]
    exact h t
  refine Nat.add_le_add_left (le_trans (Finset.sum_le_sum (fun t _ => hh t)) ?_) _
  rw [Multiset.toFinset_sum_count_eq]
  exact card_roots' p

theorem Curve.listed.infinity (hs : y.listed S) :
    (layer S none).card ≤ if y.infinite then 1 else 0 := by
  split
  · exact hs.infty
  next hi =>
    by_contra! he
    obtain ⟨m,hm⟩ := Finset.card_pos.mp he
    exact hi ⟨_,hs.member hm⟩

end
end StructureCompetition.SevenMarks
