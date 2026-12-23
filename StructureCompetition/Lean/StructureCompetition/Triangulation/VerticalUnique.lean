module

public import StructureCompetition.Triangulation.Pivot

/-! The mass projection and ordinary height distinguish all simplex points, including collapsed edges. -/
@[expose] public section
namespace StructureCompetition.Triangulation
open Set Filter Topology RealProjection SemiGeometry Intrinsic.Marked
noncomputable section
open scoped Classical

namespace Prism

variable {V T : Type} [Fintype V] [Fintype T] {n : ℕ}

variable {h : Level V T n} {z w : V × T → ℝ} {i j k l : Fin (n+1)} {p q : ℕ}
  {K : Set (V → ℝ)}

omit [Fintype T] in
lemma Cell.range (a : Cell h i j p z) (ij : i ≤ j) (v : V) (t : T) (hp : 0 < z (v,t)) :
    level h i v ≤ h.value t ∧ h.value t ≤ level h j v := by
  rcases a v t hp with ⟨rfl,_⟩|⟨rfl,_⟩
  · exact ⟨le_rfl,h.ordered v ij⟩
  exact ⟨h.ordered v ij,le_rfl⟩

lemma Cell.before (a : Cell h i j p z) (b : Cell h k l q w)
    (ij : i ≤ j) (kl : k ≤ l) (jk : j ≤ k)
    (hz : normalized z) (hw : normalized w) (e : base z = base w)
    (u : total h z = total h w) : z = w :=
  across_cut hz hw e u (h.key k)
    (fun v t ht => (a.range ij v t ht).2.trans (h.ordered v jk))
    (fun v t ht => (b.range kl v t ht).1)

lemma Cell.sweep (a : Cell h i j p z) (b : Cell h i j q w)
    (ij : i ≤ j) (lt : p < q)
    (hz : normalized z) (hw : normalized w) (e : base z = base w)
    (u : total h z = total h w) : z = w := by
  refine across_cut hz hw e u (prior h i j q) ?_ ?_
  · intro v t ht
    unfold prior
    split
    · exact (a.range ij v t ht).2
    next ge =>
      rcases a v t ht with ⟨rfl,_⟩|⟨_,le⟩
      · exact le_rfl
      exact (ge (le.trans_lt lt)).elim
  intro v t ht
  unfold prior
  split
  · next lt' =>
    rcases b v t ht with ⟨_,ge⟩|⟨rfl,_⟩
    · exact (lt'.not_ge ge).elim
    exact le_rfl
  exact (b.range ij v t ht).1

lemma unique {z w : V × T → ℝ} (hz : z ∈ domain h K) (hw : w ∈ domain h K)
    (e : base z = base w) (u : total h z = total h w) : z = w := by
  obtain ⟨nz,_,i,j,p,ij,a⟩ := hz
  obtain ⟨nw,_,k,l,q,kl,b⟩ := hw
  by_cases jk : j ≤ k
  · exact a.before b ij.1 kl.1 jk nz nw e u
  by_cases li : l ≤ i
  · exact (b.before a kl.1 ij.1 li nw nz e.symm u.symm).symm
  have ik := ((kl.2 i).resolve_right li).antisymm ((ij.2 k).resolve_right jk)
  have jl := ((kl.2 j).resolve_left jk).antisymm ((ij.2 l).resolve_left li)
  subst k
  subst l
  rcases lt_trichotomy p q with lt|rfl|gt
  · exact a.sweep b ij.1 lt nz nw e u
  · exact a.same b nz nw e u
  exact (b.sweep a ij.1 gt nw nz e.symm u.symm).symm

end Prism

end
end StructureCompetition.Triangulation
