import FamilyBoundCoordinates

/-! A semialgebraic family is specified by its incidence in coefficient
space. The old space need not come with a continuously varying basis.
The two readouts are recovered from 2d + 1 numbers on finitely many
semialgebraic graphs, where d = n - 1. -/
namespace MF25.FullOrbit.FamilyBound
open Polynomial StructureCompetition.PencilSelection StructureCompetition.PrefixFamilies
open MultiplicationBudget.DropUnion StructureCompetition.RealProjection StructureCompetition.SemiGeometry
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 1200000
set_option maxRecDepth 6000

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
variable {h n d s r f : ℕ} {A : Set E} {V : E → Reg}

abbrev OldBase (E : Type*) (d : ℕ) := ((E × Model d) × Model d) × ℝ
abbrev OldRows (h : ℕ) := VectorAt h × VectorAt h
abbrev Chart (E : Type*) (h d : ℕ) := OldBase E d × OldRows h

def incidence (A : Set E) (V : E → Reg) (z : E × VectorAt h) : Prop :=
  z.1 ∈ A ∧ polynomial z.2 ∈ V z.1

def links (A : Set E) (V : E → Reg) (a : Labels h d) (z : Chart E h d) : Prop :=
  incidence A V (z.1.1.1.1,z.2.1) ∧ incidence A V (z.1.1.1.1,z.2.2) ∧
  z.2.1 0 = 0 ∧ z.2.2 0 = z.1.2 ∧
  sample a z.2.1 = z.1.1.1.2 ∧ sample a z.2.2 = z.1.1.2

def graph (A : Set E) (V : E → Reg) (a : Labels h d) : Set (Chart E h d) :=
  {z | links A V a z ∧ ∀ w, links A V a (z.1,w) → w=z.2}

omit [FiniteDimensional ℝ E] in
theorem graph_semi (hi : Semi (incidence (h:=h) A V)) (a : Labels h d) :
    Semi (fun z => z ∈ graph A V a) := by
  have hq : PMap (sample a) := pmap_pi fun i => PMap.proj (a i)
  have hx : PMap (fun z : Chart E h d => z.1.1.1.1) :=
    PMap.fst.comp (PMap.fst.comp (PMap.fst.comp PMap.fst))
  have hn : PMap (fun z : Chart E h d => z.2.1) := PMap.fst.comp PMap.snd
  have hk : PMap (fun z : Chart E h d => z.2.2) := PMap.snd.comp PMap.snd
  have hl : Semi (links A V a) :=
    (hi.preimage (hx.prod hn)).and ((hi.preimage (hx.prod hk)).and
      (((isPoly_coord 0).comp hn).zero.and
        ((((isPoly_coord 0).comp hk).eq (PMap.snd.comp PMap.fst).scalar).and
          ((semi_eq (hq.comp hn) (PMap.snd.comp (PMap.fst.comp (PMap.fst.comp PMap.fst)))).and
            (semi_eq (hq.comp hk) (PMap.snd.comp (PMap.fst.comp PMap.fst)))))))
  have hb : PMap (fun z : Chart E h d × OldRows h => (z.1.1,z.2)) :=
    (PMap.fst.comp PMap.fst).prod PMap.snd
  have hu : Semi (fun z : Chart E h d × OldRows h => links A V a (z.1.1,z.2) → z.2=z.1.2) :=
    (hl.preimage hb).imp
      (semi_eq PMap.snd (PMap.snd.comp PMap.fst))
  exact hl.and hu.forall_vector

theorem graph_dimension (ha : Semi (fun x => x ∈ A)) (hi : Semi (incidence (h:=h) A V))
    (a : Labels h d) :
    dimension (graph A V a) ≤ dimension A + d + d + 1 := by
  let B := A ×ˢ (Set.univ : Set (Model d))
  let D := B ×ˢ (Set.univ : Set (Model d))
  let S := D ×ˢ (Set.univ : Set ℝ)
  have hs : Semi (fun z => z ∈ S) := by
    apply (ha.preimage (show PMap (fun z : OldBase E d => z.1.1.1) from
      PMap.fst.comp (PMap.fst.comp PMap.fst))).congr
    intro z
    simp [S,D,B]
  have h0 : dimension (graph A V a) ≤ dimension S := by
    apply dimension_unique_fiber_le hs (graph_semi hi a)
    · rintro _ ⟨z,hz,rfl⟩
      exact ⟨⟨⟨hz.1.1.1,Set.mem_univ _⟩,Set.mem_univ _⟩,Set.mem_univ _⟩
    intro x p hp q hq
    exact hq.2 _ hp.1
  have h1 : dimension S ≤ dimension D + 1 := dimension_prod_univ_real_le D
  have h2 : dimension D ≤ dimension B + d := dimension_prod_univ_model_le d B
  have h3 : dimension B ≤ dimension A + d := dimension_prod_univ_model_le d A
  omega

theorem read_unique {W : Reg} {a : Labels h d} (hs : separates W a)
    {v : VectorAt h} {p : ℝ[X]} (hv : polynomial v ∈ W) (hp : p ∈ W)
    (c : v 0 = p.coeff 0) (e : sample a v = sample a (vector h p)) :
    v = vector h p := by
  have read : vector h (polynomial v) = v := funext (polynomial_coeff v)
  have eq : polynomial v = p := hs _ _ hv hp ((polynomial_coeff v 0).trans c) (by rw [read,e])
  rw [←eq,read]

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] in
theorem chart_cover {x : E} {a : Labels h d} (hx : x ∈ A)
    (hd : bounded (V x) h) (hs : separates (V x) a)
    {N K : ℝ[X]} (hn : N ∈ V x) (hz : N.coeff 0=0) (hk : K ∈ V x) :
    ∃ z ∈ graph A V a, polynomial z.2.1=N ∧ polynomial z.2.2=K := by
  have u := recover (hd _ hn)
  have w := recover (hd _ hk)
  let z : Chart E h d :=
    ((((x,sample a (vector h N)),sample a (vector h K)),K.coeff 0),vector h N,vector h K)
  refine ⟨z,⟨⟨⟨hx,by change polynomial (vector h N) ∈ V x; rwa [u]⟩,
    ⟨hx,by change polynomial (vector h K) ∈ V x; rwa [w]⟩,hz,rfl,rfl,rfl⟩,?_⟩,u,w⟩
  intro y hy
  exact Prod.ext (read_unique hs hy.1.2 hn (hy.2.2.1.trans hz.symm) hy.2.2.2.2.1)
    (read_unique hs hy.2.1.2 hk hy.2.2.2.1 hy.2.2.2.2.2)

#print axioms graph_dimension
#print axioms chart_cover
end
end MF25.FullOrbit.FamilyBound
