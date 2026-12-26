module

public import RankCompetition.TR05.FanCluster
public import RankCompetition.TR05.FanValues
public import RankCompetition.TR05.FanPair

/-!
Realize prescribed angular colors by using a negative sign at
one site on the marked star and assigning its color to the corner.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

open Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)}

namespace Face
variable {p : Full n} (F : Face p S) (o : I) (g : I → Coord p S → B)
  {a : Keys I (Coord p S) B → Cell n S} (ha : Code a) (ho : a (.inl o) = origin p S)

def assignment : Tips I (Coord p S) → B × Bool
  | none => (g o F.e,false)
  | some (i,k) => if i=o ∧ k=F.e then (g o F.f,true) else (g i k,false)

def output (ha : Code a) (ho : a (.inl o) = origin p S) :=
  (F.tile o a ha ho).net.project p (F.assignment o g)

theorem values (i : Tips I (Coord p S)) :
    F.output o g ha ho (Vertices.point (chart p S) (F.term a i)) =
    mark (F.assignment o g i) :=
  (F.tile o a ha ho).by_tip p _ i

theorem main (i : I) (hi : i ≠ o) :
    Ordinary p (a (.inl i)) (F.output o g ha ho) (g i) := by
  refine ⟨(F.tile o a ha ho).black p _ i,fun k => ?_⟩
  have h := F.values o g ha ho (some (i,k))
  rw [term,assignment,ite_eq_right (fun h => hi h.1)] at h
  exact h

theorem rays (k : Coord p S) :
    F.output o g ha ho (Vertices.point (chart p S) ((chart p S).site k)) =
      mark (F.assignment o g (some (o,k))) := by
  have h := F.values o g ha ho (some (o,k))
  rw [term,ho,star_pivot] at h
  exact h

theorem twin (hi : Function.Injective (g o)) :
    Vertices.Pair (chart p S) F.e F.f F.q (F.output o g ha ho) (g o) := by
  refine ⟨F.diff,by rw [F.top]; ext; simp,hi,?_,?_,?_,F.values o g ha ho none,?_⟩
  · have h := (F.tile o a ha ho).black p (F.assignment o g) o
    rw [ho] at h
    exact h
  · rw [rays,assignment,ite_eq_left ⟨rfl,rfl⟩]
    rfl
  · intro i he
    rw [rays,assignment,ite_eq_right (fun h => he h.2)]
    rfl
  intro x hx b hb
  apply (F.tile o a ha ho).confined p (F.assignment o g) o x (by
    rw [ho]
    exact Close.low _ _ hx)
  rintro (_|⟨j,k⟩) hj
  · exact fun he => hb ⟨F.e,he⟩
  change j = o at hj
  subst j
  rw [assignment]
  split
  · exact fun he => hb ⟨F.f,he⟩
  exact fun he => hb ⟨k,he⟩

end Face

end RankCompetition.TR05.Fan
