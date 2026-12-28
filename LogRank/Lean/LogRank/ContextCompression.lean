module

public import LogRank.VariableGates

/-! Select a list of actual two-sided tests from a product of
three spaces. Only the first endpoint pays for the gate value. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Contexts

open Finset Orbit Address Profile
variable {X I Q K : Type} [DecidableEq I] [DecidableEq Q]
    {a : X → I → Q} {H : K → Finset I} {F : X → Finset I → Bool} {g : X → X → Bool}
    {m n d r t s R : ℕ}

variable [Fintype X] [Fintype K]

def mark (a : X → I → Q) (F : X → Finset I → Bool) (H : K → Finset I)
    (z : X × X) (c : Pair a H) :=
  failures F H z.1 c.key &&
    (matchesAt a H z.1 (c.key,c.side false) && matchesAt a H z.2 (c.key,c.side true))

omit [DecidableEq I] [Fintype X] [Fintype K] in
theorem mark_iff (x y : X) (c : Pair a H) :
    mark a F H (x,y) c = true ↔ side F c x false ∧ side F c y true := by
  simp [mark,failures,matchesAt,side,and_assoc,and_comm]

omit [DecidableEq I] in
theorem mark_rank (a : X → I → Q) (H : K → Finset I) (F : X → Finset I → Bool) :
    (bitMatrix (mark a F H)).rank ≤
      (bitMatrix (failures F H)).rank * (bitMatrix (matchesAt a H)).rank^2 := by
  let U := matchesAt a H
  apply (rank_pullInputs (Dilute.table (failures F H) (Dilute.table U U))
    (fun z : X × X => (z.1,z))
    (fun c : Pair a H => (c.key,((c.key,c.side false),(c.key,c.side true))))).trans
  rw [Dilute.rank_table,Dilute.rank_table,sq]

def ListCovers (a : X → I → Q) (F : X → Finset I → Bool) (H : K → Finset I)
    (c : Fin m → Pair a H) :=
  ∀ x y, Witness a F H x y → ∃ i, side F (c i) x false ∧ side F (c i) y true

omit [DecidableEq I] in
theorem compress (a : X → I → Q) (he : ∀ x, F x ∅ = true) (H : K → Finset I) :
    ∃ m ≤ (bitMatrix (failures F H)).rank * (bitMatrix (matchesAt a H)).rank^2,
      ∃ c : Fin m → Pair a H, ListCovers a F H c := by
  obtain ⟨c,hc⟩ := row_separator (mark a F H)
  refine ⟨_,mark_rank a H F,c,fun x y hy => ?_⟩
  have hz (u : Pair a H) : mark a F H (x,x) u = false := by
    apply Bool.eq_false_iff.mpr
    intro hx
    exact (mark_iff _ _ _ |>.mp hx).elim (sides_exclude he u x)
  by_contra! hk
  have ht : mark a F H (x,y) = mark a F H (x,x) := by
    apply (hc _ _).mpr
    intro i
    rw [hz,Bool.eq_false_iff]
    intro hu
    obtain ⟨hl,hr⟩ := (mark_iff _ _ _).mp hu
    exact hk i hl hr
  obtain ⟨u,hu⟩ := witnessed hy
  have hv := (mark_iff _ _ _).mpr hu
  rw [ht,hz] at hv
  contradiction

end LogRank.Contexts
