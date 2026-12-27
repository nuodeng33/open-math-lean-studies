module

public import RankCompetition.NR01.GaleFlagDiagram

/-!
# The two involutions on the incident pairs
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

variable {α β : Type*} (D : Diagram α β)

abbrev Edge := {p : α × β // D.S p.1 p.2 = 0}

def flipX (e : D.Edge) : D.Edge :=
  let ex := (D.col _ _ e.property).exists
  ⟨(ex.choose,e.val.2),ex.choose_spec.1⟩

def flipY (e : D.Edge) : D.Edge :=
  let ex := (D.row _ _ e.property).exists
  ⟨(e.val.1,ex.choose),ex.choose_spec.1⟩

theorem flipX_same (e : D.Edge) : (D.flipX e).val.2 = e.val.2 := rfl
theorem flipY_same (e : D.Edge) : (D.flipY e).val.1 = e.val.1 := rfl

theorem flipX_ne (e : D.Edge) : (D.flipX e).val.1 ≠ e.val.1 :=
  (D.col _ _ e.property).exists.choose_spec.2

theorem flipY_ne (e : D.Edge) : (D.flipY e).val.2 ≠ e.val.2 :=
  (D.row _ _ e.property).exists.choose_spec.2

theorem same_X (e f : D.Edge) (h : f.val.1 = e.val.1) :
    f = e ∨ f = D.flipY e := by
  by_cases he : f.val.2 = e.val.2
  · exact Or.inl (Subtype.ext (Prod.ext h he))
  have hx : D.S e.val.1 f.val.2 = 0 := by rw [← h];exact f.property
  exact Or.inr (Subtype.ext (Prod.ext h ((D.row _ _ e.property).unique
    ⟨hx,he⟩ ⟨(D.flipY e).property,D.flipY_ne _⟩)))

theorem same_Y (e f : D.Edge) (h : f.val.2 = e.val.2) :
    f = e ∨ f = D.flipX e := by
  by_cases he : f.val.1 = e.val.1
  · exact Or.inl (Subtype.ext (Prod.ext he h))
  have hy : D.S f.val.1 e.val.2 = 0 := by rw [← h];exact f.property
  exact Or.inr (Subtype.ext (Prod.ext ((D.col _ _ e.property).unique
    ⟨hy,he⟩ ⟨(D.flipX e).property,D.flipX_ne _⟩) h))

theorem flipX_twice (e : D.Edge) : D.flipX (D.flipX e) = e :=
  ((D.same_Y (D.flipX e) e rfl).resolve_left fun h =>
    D.flipX_ne e (congrArg (fun z => z.val.1) h.symm)).symm

theorem flipY_twice (e : D.Edge) : D.flipY (D.flipY e) = e :=
  ((D.same_X (D.flipY e) e rfl).resolve_left fun h =>
    D.flipY_ne e (congrArg (fun z => z.val.2) h.symm)).symm

def advance (e : D.Edge) := D.flipY (D.flipX e)

theorem advance_inj : Function.Injective D.advance :=
  (Function.Involutive.injective D.flipY_twice).comp (Function.Involutive.injective D.flipX_twice)

theorem advance_X (e : D.Edge) : (D.advance e).val.1 ≠ e.val.1 := D.flipX_ne _

theorem advance_Y (e : D.Edge) : (D.advance e).val.2 ≠ e.val.2 := D.flipY_ne (D.flipX e)

theorem advance_zero (e : D.Edge) : D.S (D.advance e).val.1 e.val.2 = 0 :=
  (D.flipX e).property


end Diagram

end RankCompetition.NR01.Gale.Flag
