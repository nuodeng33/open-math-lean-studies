module

public import RankCompetition.TR05.FanLocal
public import RankCompetition.TR05.FanAssign
public import RankCompetition.TR05.FanCode

/-!
One actor for the two marked labels together, and one actor per
ordinary active label. Only the current batch is separated geometrically.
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

abbrev Actors (H : Labels I) (U : Finset I) := Option ↥(simple H U)

variable (H : Labels I) (U : Finset I)

def slot (i : I) : Actors H U := if h : i ∈ simple H U then some ⟨i,h⟩ else none

def name : Actors H U → I
  | none => H.b
  | some i => i.val

theorem slot_at {i : I} (hi : i ∈ simple H U) :
    slot H U i = some ⟨i,hi⟩ := by simp [slot,hi]

theorem name_at {i : I} (hi : i ∈ simple H U) : name H U (slot H U i) = i := by
  rw [slot_at H U hi];rfl

abbrev Pool (H : Labels I) (U : Finset I) (K B : Type) := Keys (Actors H U) K B

variable {p : Full n} (F : Face p S)
  (a : Pool H U (Coord p S) B → Cell n S) (ha : Code a)
  (ho : a (.inl none) = origin p S)

def actor (i : I) := a (.inl (slot H U i))

include ha ho in
theorem actors_far {i : I} (hi : i ∈ simple H U) (q : Cell n S) (hq : Close q (origin p S)) :
    actor H U a i ≠ q := by
  intro he
  have h : Close (actor H U a i) (a (.inl none)) := by rwa [he,ho]
  have hh : Sum.inl (slot H U i) = (.inl none : Pool H U (Coord p S) B) :=
    ha.agrees (Close.refl _) h
  simp [slot_at H U hi] at hh

include ha ho in
theorem actors_separated :
    Separated H U (chart p S) (actor H U a) F.e F.f := by
  refine ⟨F.diff,?_,?_,?_,?_⟩
  · intro i hi j hj he
    have hh : slot H U i = slot H U j :=
      Sum.inl.inj (ha.agrees (i := .inl (slot H U i)) (j := .inl (slot H U j))
        (Close.refl _) (by rw [show a (.inl (slot H U i)) = a (.inl (slot H U j)) from he]
                           exact Close.refl _))
    exact (name_at H U hi).symm.trans ((congrArg (name H U) hh).trans (name_at H U hj))
  · exact fun _ hi => actors_far H U a ha ho hi _ (Close.refl _)
  · exact fun _ hi => actors_far H U a ha ho hi _ (Close.low _ _ (by rw [Chart.single];simp))
  exact fun _ hi => actors_far H U a ha ho hi _ (Close.low _ _ (by rw [Chart.single];simp))

end RankCompetition.TR05.Fan
