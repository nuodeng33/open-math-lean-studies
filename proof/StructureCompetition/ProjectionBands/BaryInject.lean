module

public import StructureCompetition.ProjectionBands.BaryOrder

/-! Separate a nonzero coefficient in the difference of two decompositions. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

theorem injective (K : Set (V → ℝ)) : InjOn realize (carrier K) := by
  intro l hl m hm h
  let S := Finset.univ.filter fun σ => l σ ≠ m σ
  have mem (σ) : σ ∈ S ↔ l σ ≠ m σ := by simp [S]
  have pos (σ) (hs : σ ∈ S) : σ ∈ support l ∨ σ ∈ support m := by
    rcases (hl.1.1 σ).eq_or_lt with h₁ | h₁
    · exact Or.inr ((hm.1.1 σ).lt_of_ne (h₁.trans_ne ((mem σ).mp hs)))
    exact Or.inl h₁
  have ne (σ) (hs : σ ∈ S) : σ.Nonempty := by
    rcases pos σ hs with h|h
    · exact (hl.2.2 _ h).1
    exact (hm.2.2 _ h).1
  have pair (σ) (hs : σ ∈ S) (τ) (ht : τ ∈ S) : σ ≤ τ ∨ τ ≤ σ := by
    rcases pos σ hs with a|a <;> rcases pos τ ht with b|b
    · exact hl.2.1 _ a _ b
    · exact joint hl hm h a b
    · exact joint hm hl h.symm a b
    exact hm.2.1 _ a _ b
  by_contra diff
  obtain ⟨τ,hτ⟩ := Function.ne_iff.mp diff
  obtain ⟨σ,hσ,i,hi,unique⟩ := outer_vertex S ⟨τ,(mem τ).mpr hτ⟩ ne pair
  have hz : (∑ ρ, part (l-m) ρ i) = 0 := by
    change realize (l-m) i = 0
    rw [map_sub,h,sub_self]
    rfl
  rw [Finset.sum_eq_single_of_mem σ (Finset.mem_univ _) (fun ρ _ hρ => ?_)] at hz
  · have hc : (σ.card : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Finset.card_pos.mpr (ne _ hσ)).ne'
    rw [part,ite_eq_left hi,Pi.sub_apply,div_eq_zero_iff] at hz
    exact (mem σ).mp hσ (sub_eq_zero.mp (hz.resolve_right hc))
  by_cases e : l ρ = m ρ
  · simp [part,e]
  exact ite_eq_right (unique ρ ((mem ρ).mpr e) hρ)

end Bary

end
end StructureCompetition.ProjectionBands
