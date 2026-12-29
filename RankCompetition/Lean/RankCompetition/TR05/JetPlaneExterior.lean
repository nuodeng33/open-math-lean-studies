module

public import RankCompetition.TR05.JetPlaneCell

/-!
Place one matrix on an unused entry or on a pair of adjacent entries with distinct active slopes.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Jet

namespace Plane
open RankCompetition.TR05.Group
variable {A B C I L J D : Type}

namespace Coordinates
variable (G : Coordinates A B I) {P : Type}

abbrev Avail (P : Type) :=
  ({x // G.vacantX x} × {y // G.vacantY y}) ⊕ (P × {y // G.vacantY y}) ⊕
    ({x // G.vacantX x} × P)

def tag (e : P × Bool ↪ I) (z : G.Avail P) (d : Bool) : A × B :=
  match z with
  | .inl (a,b) => (a.val,b.val)
  | .inr (.inl (i,b)) => (G.x (e (i,d)),b.val)
  | .inr (.inr (a,i)) => (a.val,G.y (e (i,d)))

def offer (e : P × Bool ↪ I) (z : G.Avail P) : Point A B :=
  match z with
  | .inl (a,b) => (Twin.spike a.val,Twin.spike b.val)
  | .inr (.inl (i,b)) =>
    (Twin.spike (G.x (e (i,false))) + Twin.spike (G.x (e (i,true))),Twin.spike b.val)
  | .inr (.inr (a,i)) =>
    (Twin.spike a.val,Twin.spike (G.y (e (i,false))) + Twin.spike (G.y (e (i,true))))

theorem read_offer (e : P × Bool ↪ I) (z w : G.Avail P) (d : Bool) :
    value (G.offer e z) (G.tag e w d).1 (G.tag e w d).2 = if w = z then 1 else 0 := by
  rcases z with ⟨a,b⟩|⟨i,b⟩|⟨a,i⟩ <;>
    rcases w with ⟨a',b'⟩|⟨j,b'⟩|⟨a',j⟩
  · simp [value,offer,tag,Twin.spike,Subtype.ext_iff]
    split_ifs <;> simp_all
  · simp [value,offer,tag,Twin.spike,Ne.symm (a.property _)]
  · simp [value,offer,tag,Twin.spike,Ne.symm (b.property _)]
  · simp [value,offer,tag,Twin.spike,a'.property _]
  · cases d <;> simp [value,offer,tag,Twin.spike,Subtype.ext_iff]
    all_goals split_ifs <;> simp_all
  · simp [value,offer,tag,Twin.spike,Ne.symm (b.property _)]
  · simp [value,offer,tag,Twin.spike,b'.property _]
  · simp [value,offer,tag,Twin.spike,Ne.symm (a.property _)]
  cases d <;> simp [value,offer,tag,Twin.spike,Subtype.ext_iff]
  all_goals split_ifs <;> simp_all

end Coordinates

end Plane

end RankCompetition.TR05.Jet
