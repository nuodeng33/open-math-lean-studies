module

public import StructureCompetition.FiniteCover

/-! INTRINSIC §1. Three distinct maximal closed outputs. Every deletion preserves coverage. -/
@[expose] public section
namespace StructureCompetition.IntrinsicExamples
open Set
open scoped Classical
noncomputable section

def site (i : Fin 3) := (i.val : ℝ)
def triangle := Set.range site
def edge (i : Fin 3) := triangle \ {site i}

theorem site_injective : Function.Injective site := by
  intro i j h
  exact Fin.ext (Nat.cast_injective (R := ℝ) h)

theorem third : ∀ i j : Fin 3, ∃ k : Fin 3, k ≠ i ∧ k ≠ j := by decide

theorem live_edge (i : Fin 3) : (edge i).Nonempty := by
  obtain ⟨k,h,_⟩ := third i i
  exact ⟨site k,mem_range_self k,site_injective.ne h⟩

theorem closed_edge (i : Fin 3) : IsClosed (edge i) :=
  ((Set.finite_range site).subset (show edge i ⊆ triangle from sdiff_subset)).isClosed

theorem exact_edge (i : Fin 3) : closedAttainable edge i = edge i := (closed_edge i).closure_eq

theorem maximal_edge (i j : Fin 3) (sub : closedAttainable edge i ⊆ closedAttainable edge j) :
    i = j := by
  rw [exact_edge,exact_edge] at sub
  by_contra ne
  exact (sub (show site j ∈ edge i from ⟨mem_range_self j,site_injective.ne (Ne.symm ne)⟩)).2 rfl

theorem deletion (i : Fin 3) :
    triangle ⊆ ⋃ (j : Fin 3) (_ : j ≠ i), closedAttainable edge j := by
  rintro _ ⟨j,rfl⟩
  obtain ⟨k,hi,hj⟩ := third i j
  exact Set.mem_iUnion₂.mpr ⟨k,hi,by rw [exact_edge];exact ⟨mem_range_self _,site_injective.ne hj.symm⟩⟩

theorem triangle_cover : triangle ⊆ ⋃ j, closedAttainable edge j := by
  intro x hx
  obtain ⟨j,_,h⟩ := Set.mem_iUnion₂.mp (deletion 0 hx)
  exact Set.mem_iUnion.mpr ⟨j,h⟩

theorem private_fails (i : Fin 3) :
    ¬ ∃ x ∈ triangle, x ∈ closedAttainable edge i ∧
      (∀ j ≠ i, x ∉ closedAttainable edge j) ∧
      ∃ U : Set ℝ, IsOpen U ∧ x ∈ U ∧ ∀ j ≠ i, Disjoint (triangle ∩ U) (closedAttainable edge j) :=
  fun h => (private_target_characterization edge triangle_cover i).mpr h (deletion i)

theorem redundant_maxima :
    IsCompact triangle ∧ triangle.Nonempty ∧
      (∀ i, IsClosed (edge i) ∧ (edge i).Nonempty) ∧
      Function.Injective (closedAttainable edge) ∧
      (∀ i j, closedAttainable edge i ⊆ closedAttainable edge j → i = j) ∧
      (triangle ⊆ ⋃ j, closedAttainable edge j) ∧
      ∀ i, (triangle ⊆ ⋃ (j : Fin 3) (_ : j ≠ i), closedAttainable edge j) ∧
        ¬ ∃ x ∈ triangle, x ∈ closedAttainable edge i ∧ ∀ j ≠ i, x ∉ closedAttainable edge j := by
  refine ⟨(Set.finite_range _).isCompact,⟨site 0,mem_range_self _⟩,fun i => ⟨closed_edge i,live_edge i⟩,
    fun i j h => maximal_edge i j h.subset,maximal_edge,triangle_cover,fun i => ⟨deletion i,?_⟩⟩
  rintro ⟨x,hx,_,priv⟩
  obtain ⟨j,ne,mem⟩ := Set.mem_iUnion₂.mp (deletion i hx)
  exact priv j ne mem

end
end StructureCompetition.IntrinsicExamples
