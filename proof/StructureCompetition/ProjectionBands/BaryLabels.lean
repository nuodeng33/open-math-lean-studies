module

public import StructureCompetition.ProjectionBands.Subdivision

/-! The vertices of a barycentric simplex are nested nonempty faces. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

namespace Bary

def Nested (l : Finset V → ℝ) :=
  ∀ σ ∈ support l, ∀ τ ∈ support l, σ ≤ τ ∨ τ ≤ σ

def Admits (K : Set (V → ℝ)) (σ : Finset V) :=
  σ.Nonempty ∧ ∃ x ∈ K, (σ : Set V) ⊆ support x

def carrier (K : Set (V → ℝ)) :=
  {l : Finset V → ℝ | normalized l ∧ Nested l ∧ ∀ σ ∈ support l, Admits K σ}

variable {K : Set (V → ℝ)} {l : Finset V → ℝ}

theorem downward (hl : l ∈ carrier K) (y : Finset V → ℝ) (hy : normalized y)
    (sub : support y ⊆ support l) : y ∈ carrier K :=
  ⟨hy,fun s hs t ht => hl.2.1 s (sub hs) t (sub ht),fun s hs => hl.2.2 s (sub hs)⟩

omit [Fintype V] in
lemma Nested.maximum (S : Finset (Finset V)) (hn : S.Nonempty)
    (pair : ∀ σ ∈ S, ∀ τ ∈ S, σ ≤ τ ∨ τ ≤ σ) :
    ∃ σ ∈ S, ∀ τ ∈ S, τ ≤ σ := by
  obtain ⟨σ,hσ,best⟩ := Finset.exists_max_image S Finset.card hn
  refine ⟨σ,hσ,fun τ hτ => ?_⟩
  rcases pair τ hτ σ hσ with h|h
  · exact h
  by_contra ne
  exact (best τ hτ).not_gt (Finset.card_lt_card ⟨h,ne⟩)

theorem top_label (hl : l ∈ carrier K) : ∃ σ, IsGreatest (support l) σ := by
  let S := Finset.univ.filter fun σ => 0 < l σ
  have mem (σ : Finset V) : σ ∈ S ↔ σ ∈ support l := by simp [S,support]
  have hn : S.Nonempty := by
    by_contra h
    have hz : ∀ σ, l σ = 0 := fun σ =>
      le_antisymm (not_lt.mp fun hp => h ⟨σ,(mem σ).mpr hp⟩) (hl.1.1 σ)
    have sum := hl.1.2
    simp [hz] at sum
  obtain ⟨σ,hσ,ht⟩ := Nested.maximum S hn
    fun i hi j hj => hl.2.1 i ((mem i).mp hi) j ((mem j).mp hj)
  exact ⟨σ,(mem σ).mp hσ,fun τ hτ => ht τ ((mem τ).mpr hτ)⟩

end Bary

end
end StructureCompetition.ProjectionBands
