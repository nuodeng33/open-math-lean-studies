module

public import StructureCompetition.Triangulation.Realization
public import StructureCompetition.ProjectionBands.Flags

/-! A family of normalized vectors closed under taking faces is a compact semialgebraic set. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

open ProjectionBands

variable {V : Type} [Fintype V] {K : Set (V → ℝ)}

def Faces (K : Set (V → ℝ)) :=
  ∀ x ∈ K, ∀ y, normalized y → support y ⊆ support x → y ∈ K

def piece (K : Set (V → ℝ)) (S : Set V) (x : V → ℝ) :=
  (∃ y ∈ K, support y = S) ∧ normalized x ∧ ∀ i : V, 0 < x i → i ∈ S

lemma pieces (hs : ∀ x ∈ K, normalized x) (hd : Faces K) (x : V → ℝ) :
    x ∈ K ↔ ∃ S : Set V, piece K S x := by
  refine ⟨fun hx => ⟨support x,⟨x,hx,rfl⟩,hs x hx,fun _ h => h⟩,?_⟩
  rintro ⟨_,⟨y,hy,rfl⟩,hx,sub⟩
  exact hd y hy x hx (fun i => sub i)

lemma compact_faces (hs : ∀ x ∈ K, normalized x) (hd : Faces K) : IsCompact K := by
  refine compact_normalized K ?_ hs
  have e : K = ⋃ S : Set V, {x | piece K S x} := by
    ext x
    rw [pieces hs hd]
    simp only [Set.mem_iUnion,Set.mem_ofPred_eq]
  rw [e]
  apply isClosed_iUnion_of_finite
  intro S
  have hn : IsClosed {x : V → ℝ | normalized x} := by
    unfold normalized
    rw [Set.ofPred_and]
    exact (Bary.all_closed fun i => isClosed_le continuous_const (continuous_apply i)).inter
      (isClosed_eq (by fun_prop) continuous_const)
  have ht : IsClosed {x : V → ℝ | ∀ i, 0 < x i → i ∈ S} :=
    Bary.all_closed fun i => Bary.guard_closed i isClosed_const
  exact isClosed_const.inter (hn.inter ht)

lemma semi_faces (hs : ∀ x ∈ K, normalized x) (hd : Faces K) :
    Semi (fun x => x ∈ K) := by
  have hn : Semi (fun x : V → ℝ => normalized x) :=
    (Semi.all_finite (p := fun i (x : V → ℝ) => 0 ≤ x i)
      fun i => (IsPoly.const 0).le (PMap.proj i).scalar).and (Bary.sum_poly.eq (.const 1))
  refine Semi.congr (P := fun x => ∃ S : Set V, piece K S x) ?_ (fun x => (pieces hs hd x).symm)
  refine Semi.some_finite fun S => (Semi.const _).and (hn.and ?_)
  exact Semi.all_finite fun i => (PMap.proj i).scalar.positive.imp (Semi.const _)

end
end StructureCompetition.Triangulation
