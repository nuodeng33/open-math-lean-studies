import Mathlib.Data.Fintype.Pi
import Mathlib.Data.Fintype.Option
import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Image
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

/-! Partial matchings encoded by involutions. Fixed slots are the singletons. -/
namespace Iso

abbrev Matching (I : Type*) := {σ : I → I // Function.Involutive σ}

variable {I : Type*} [Fintype I] [LinearOrder I]

def edges (σ : Matching I) : Finset I :=
  Finset.univ.filter fun i => i < σ.val i

def gaps (σ : Matching I) : Finset I :=
  Finset.univ.filter fun i => i = σ.val i

@[simp] theorem mem_edges {σ : Matching I} {i : I} : i ∈ edges σ ↔ i < σ.val i := by
  simp [edges]

@[simp] theorem mem_gaps {σ : Matching I} {i : I} : i ∈ gaps σ ↔ i = σ.val i := by
  simp [gaps]

variable (σ : Matching I)

omit [Fintype I] [LinearOrder I] in
@[simp] theorem twice (i : I) : σ.val (σ.val i) = i := σ.property i

theorem edges_gaps_card :
    2 * (edges σ).card + (gaps σ).card = Fintype.card I := by
  let s := (edges σ).image σ.val
  have mem_s (i : I) : i ∈ s ↔ σ.val i < i := by
    constructor
    · intro h
      obtain ⟨j, hj, rfl⟩ := Finset.mem_image.mp h
      rw [twice]
      exact mem_edges.mp hj
    · intro h
      exact Finset.mem_image.mpr ⟨σ.val i, mem_edges.mpr (by simpa using h), twice σ i⟩
  have h₁ : Disjoint (edges σ) s := Finset.disjoint_left.mpr fun i hi h =>
    (mem_edges.mp hi).not_ge ((mem_s i).mp h).le
  have h₂ : Disjoint (edges σ ∪ s) (gaps σ) := by
    apply Finset.disjoint_left.mpr
    intro i h hi
    rcases Finset.mem_union.mp h with h|h
    · exact (mem_edges.mp h).ne (mem_gaps.mp hi)
    · exact ((mem_s i).mp h).ne (mem_gaps.mp hi).symm
  have h₃ : edges σ ∪ s ∪ gaps σ = Finset.univ := by
    ext i
    simp only [Finset.mem_union, mem_edges, mem_s, mem_gaps, Finset.mem_univ, iff_true]
    exact (lt_trichotomy i (σ.val i)).elim (fun h => .inl (.inl h))
      fun h => h.elim Or.inr (fun l => .inl (.inr l))
  have hc : s.card = (edges σ).card :=
    Finset.card_image_of_injective _ σ.property.injective
  rw [← Finset.card_univ, ← h₃, Finset.card_union_of_disjoint h₂,
    Finset.card_union_of_disjoint h₁, hc]
  omega

end Iso
