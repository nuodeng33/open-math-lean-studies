module

public import StructureCompetition.ProjectionBands.Barycentric
public import StructureCompetition.Triangulation.Realization

/-! Moving a finite support test onto the greatest label of the barycentric
subdivision. The zero-dimensional case starts with a single vertex. -/
@[expose] public section
namespace StructureCompetition.ProjectionBands
open Set RealProjection Intrinsic.Marked
open scoped Classical
noncomputable section

variable {V : Type} [Fintype V]

open Triangulation

lemma compact_normalized (S : Set (V → ℝ)) (hc : IsClosed S)
    (hn : ∀ x ∈ S, normalized x) : IsCompact S := by
  refine (isCompact_Icc (a := (0 : V → ℝ)) (b := fun _ => 1)).of_isClosed_subset hc ?_
  intro x hx
  obtain ⟨h,e⟩ := hn x hx
  exact ⟨h,fun i => (Finset.single_le_sum (f := x) (fun j _ => h j)
    (Finset.mem_univ i)).trans_eq e⟩

variable {E I : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]

def flag {A : I → Set E} (q : Realization A V) : FlagRealization A (Finset V) := by
  let d := subdivide_complex q.K q.simplex q.faces
  have marked (x) (hx : x ∈ d.L) (y) (hy : y ∈ d.L) (i : Finset V)
      (h : IsGreatest (support x) i) (k : IsGreatest (support y) i) :
      ∀ a, q.g (d.g x) ∈ A a ↔ q.g (d.g y) ∈ A a := by
    obtain ⟨σ,hs,es⟩ := d.greatest x hx
    obtain ⟨τ,ht,et⟩ := d.greatest y hy
    exact q.same _ (d.bijOn.mapsTo hx) _ (d.bijOn.mapsTo hy)
      (by rw [es,et,hs.unique h,ht.unique k])
  refine { K := d.L
           compact := compact_normalized _ d.closed d.simplex
           definable := d.definable
           simplex := d.simplex
           faces := d.faces
           g := q.g ∘ d.g
           continuous := q.continuous.comp d.continuous.continuousOn d.bijOn.mapsTo
           graph := ?_
           inj := q.inj.comp d.bijOn.injOn d.bijOn.mapsTo
           cover := ?_
           same := ?_
           chain := d.chain
           greatest := ?_
           marked := marked }
  · have hp : PMap (fun z : (Finset V → ℝ) × E => (d.g z.1,z.2)) :=
      (d.poly.comp PMap.fst).prod PMap.snd
    have h : Semi (fun z : (Finset V → ℝ) × E => z.1 ∈ d.L) :=
      d.definable.preimage PMap.fst
    exact (h.and (q.graph.preimage hp)).congr fun _ =>
      ⟨fun e => ⟨e.1,e.2.2⟩,fun e => ⟨e.1,d.bijOn.mapsTo e.1,e.2⟩⟩
  · intro i x hx
    obtain ⟨y,hy,rfl⟩ := q.cover i hx
    obtain ⟨z,hz,rfl⟩ := d.bijOn.surjOn hy
    exact ⟨z,hz,rfl⟩
  · intro x hx y hy he
    obtain ⟨i,hi,_⟩ := d.greatest x hx
    exact marked x hx y hy i hi (he ▸ hi)
  intro x hx
  obtain ⟨i,hi,_⟩ := d.greatest x hx
  exact ⟨i,hi⟩

theorem canMark_zero (hd : Module.finrank ℝ E = 0) : CanMark E := by
  have : Subsingleton E := Module.finrank_zero_iff.mp hd
  intro J _ A _ _
  let o : Unit → ℝ := fun _ => 1
  have ho : normalized o := ⟨fun _ => zero_le_one,by simp [o]⟩
  have graph : Semi (fun x : Unit → ℝ => x ∈ ({o} : Set (Unit → ℝ))) := by
    have pr : IsPoly (fun x : Unit → ℝ => x ()) := (PMap.proj ()).scalar
    exact (pr.eq (.const 1)).congr fun x =>
      ⟨fun h => mem_singleton_iff.mpr (funext fun i => by cases i; exact h),
        fun h => by rw [mem_singleton_iff.mp h]⟩
  have q : Nonempty (Realization A Unit) := by
    refine ⟨{ K := {o}
              compact := isCompact_singleton
              definable := graph
              simplex := fun x hx => (mem_singleton_iff.mp hx).symm ▸ ho
              faces := ?_
              g := fun _ => 0
              continuous := continuousOn_const
              graph := ?_
              inj := fun _ hx _ hy _ =>
                (mem_singleton_iff.mp hx).trans (mem_singleton_iff.mp hy).symm
              cover := fun _ _ _ => ⟨o,mem_singleton o,Subsingleton.elim _ _⟩
              same := fun _ _ _ _ _ _ => Iff.rfl }⟩
    · intro _ _ y hy _
      apply mem_singleton_iff.mpr
      funext i
      cases i
      simpa [o] using hy.2
    have h : Semi (fun z : (Unit → ℝ) × E => z.1 ∈ ({o} : Set (Unit → ℝ))) :=
      graph.preimage PMap.fst
    exact h.congr fun _ => ⟨fun hx => ⟨hx,Subsingleton.elim _ _⟩,And.left⟩
  exact ⟨Finset Unit,inferInstance,inferInstance,⟨flag q.some⟩⟩

end
end StructureCompetition.ProjectionBands
