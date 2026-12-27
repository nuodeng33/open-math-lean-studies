module

public import RankCompetition.NR01.GaleFlagWalk

/-!
# The first return gives an alternating cycle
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

theorem return_of_eq (e : D.Edge) {i j : ℕ} (h : i < j)
    (he : D.walk e i = D.walk e j) : D.walk e (j-i) = e := by
  apply D.walk_inj i
  change D.walk (D.walk e (j-i)) i = D.walk e i
  rw [← after,Nat.sub_add_cancel h.le,he]

theorem returns [Finite α] [Finite β] (e : D.Edge) : ∃ L, 0 < L ∧ D.walk e L = e := by
  obtain ⟨i,j,hne,he⟩ := Finite.exists_ne_map_eq_of_infinite (D.walk e)
  rcases lt_or_gt_of_ne hne with h|h
  · exact ⟨j-i,by omega,D.return_of_eq e h he⟩
  exact ⟨i-j,by omega,D.return_of_eq e h he.symm⟩

structure Loop (L : ℕ) [NeZero L] where
  X : Fin L → α
  Y : Fin L → β
  injX : Function.Injective X
  injY : Function.Injective Y
  step : ∀ i : Fin L, i ≠ i+1
  here : ∀ i, D.S (X i) (Y i) = 0
  next : ∀ i, D.S (X (i+1)) (Y i) = 0

theorem loops [Finite α] [Finite β] (e : D.Edge) :
    ∃ L : ℕ, ∃ _ : NeZero L, Nonempty (D.Loop L) := by
  let L := Nat.find (D.returns e)
  have hL : 0 < L ∧ D.walk e L = e := Nat.find_spec (D.returns e)
  have hne (i j : Fin L) (h : i < j) : D.walk e i.val ≠ D.walk e j.val := by
    intro he
    have hle : L ≤ j.val-i.val := Nat.find_min' (D.returns e)
      ⟨Nat.sub_pos_of_lt h,D.return_of_eq e (Fin.lt_def.mp h) he⟩
    omega
  have hx (i j : Fin L) (h : i < j) : (D.walk e i.val).val.1 ≠ (D.walk e j.val).val.1 := by
    intro he
    exact (D.no_later e (Fin.lt_def.mp h)).1
      ((D.same_X _ _ he.symm).resolve_left (hne i j h).symm)
  have hy (i j : Fin L) (h : i < j) : (D.walk e i.val).val.2 ≠ (D.walk e j.val).val.2 := by
    intro he
    exact (D.no_later e (Fin.lt_def.mp h)).2
      ((D.same_Y _ _ he.symm).resolve_left (hne i j h).symm)
  let : NeZero L := ⟨hL.1.ne'⟩
  have h1 : 1 < L := by
    by_contra! hh
    have hl : L = 1 := by omega
    have he := hL.2
    rw [hl,walk,walk] at he
    exact D.advance_X e (congrArg (fun z => z.val.1) he)
  have step (i : Fin L) : D.walk e (i+1).val = D.advance (D.walk e i.val) := by
    rw [Fin.val_add,Fin.val_one',Nat.mod_eq_of_lt h1,← walk]
    rcases (show i.val+1 ≤ L from i.isLt).eq_or_lt with hh|hh
    · rw [hh,Nat.mod_self,show i.val.succ = L from hh,hL.2,walk]
    rw [Nat.mod_eq_of_lt hh]
  refine ⟨L,inferInstance,⟨⟨fun i => (D.walk e i.val).val.1,fun i => (D.walk e i.val).val.2,
    ?_,?_,?_,fun _ => (D.walk e _).property,?_⟩⟩⟩
  · intro i j he
    exact le_antisymm (le_of_not_gt fun h => hx _ _ h he.symm)
      (le_of_not_gt fun h => hx _ _ h he)
  · intro i j he
    exact le_antisymm (le_of_not_gt fun h => hy _ _ h he.symm)
      (le_of_not_gt fun h => hy _ _ h he)
  · intro i he
    have h := step i
    rw [← he] at h
    exact D.advance_X _ (congrArg (fun z => z.val.1) h.symm)
  intro i
  rw [step]
  exact D.advance_zero _


end Diagram

end RankCompetition.NR01.Gale.Flag
