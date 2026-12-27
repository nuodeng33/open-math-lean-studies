module

public import RankCompetition.NR01.GaleFlagPeriod
public import RankCompetition.NR01.GaleFlagPeak

/-!
# Every incident vertex of a traced segment lies in the same cycle
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Gale.Flag

open RankCompetition.NR01.Odd Filter Topology

namespace Diagram

namespace Loop

variable {α β : Type*} {D : Diagram α β} {L : ℕ} [NeZero L] (T : D.Loop L)
  {i j a b c d : Fin L} {x : α} {y : β}

theorem row_iff (i : Fin L) (y : β) :
    D.S (T.X i) y = 0 ↔ y = T.Y i ∨ y = T.Y (i-1) := by
  have hprev : D.S (T.X i) (T.Y (i-1)) = 0 := by simpa using T.next (i-1)
  have hn : i-1 ≠ i := by
    intro he
    exact T.step i ((sub_add_cancel i 1).symm.trans (congrArg (· + 1) he))
  constructor
  · intro h
    by_cases hy : y = T.Y i
    · exact Or.inl hy
    exact Or.inr ((D.row _ _ (T.here i)).unique ⟨h,hy⟩ ⟨hprev,T.injY.ne hn⟩)
  rintro (rfl|rfl)
  · exact T.here _
  exact hprev

theorem col_iff (x : α) (i : Fin L) :
    D.S x (T.Y i) = 0 ↔ x = T.X i ∨ x = T.X (i+1) := by
  constructor
  · intro h
    by_cases hx : x = T.X i
    · exact Or.inl hx
    exact Or.inr ((D.col _ _ (T.here i)).unique ⟨h,hx⟩
      ⟨T.next i,T.injX.ne (T.step i).symm⟩)
  rintro (rfl|rfl)
  · exact T.here _
  exact T.next _

theorem zero (i j : Fin L) : D.S (T.X i) (T.Y j) = 0 ↔ i = j ∨ i = j+1 := by
  rw [T.col_iff,T.injX.eq_iff,T.injX.eq_iff]

theorem pos {i j : Fin L} (h₁ : i ≠ j) (h₂ : i ≠ j+1) :
    0 < D.S (T.X i) (T.Y j) :=
  (D.nn _ _).lt_of_ne fun he => ((T.zero i j).mp he.symm).elim h₁ h₂

theorem row_mem (he : D.S (T.X i) y = 0) : y ∈ Set.range T.Y := by
  rcases (T.row_iff _ _).mp he with rfl|rfl <;> exact ⟨_,rfl⟩

theorem col_mem (he : D.S x (T.Y i) = 0) : x ∈ Set.range T.X := by
  rcases (T.col_iff _ _).mp he with rfl|rfl <;> exact ⟨_,rfl⟩

theorem open_neighbor (he : D.S x y = 0) (hn : y ∉ Set.range T.Y)
    {z : β} (hz : D.S x z = 0) : z ∉ Set.range T.Y := by
  rintro ⟨i,rfl⟩
  obtain ⟨j,rfl⟩ := T.col_mem hz
  exact hn (T.row_mem he)

theorem local_at (j : Fin L) : D.Local (T.Y j) (T.Y (j-1)) (T.Y (j+1)) (T.X j) (T.X (j+1)) := by
  have hn : j-1 ≠ j := by
    intro he
    exact T.step j ((sub_add_cancel j 1).symm.trans (congrArg (· + 1) he))
  exact D.local_at (T.here _) (T.next _) (T.injX.ne (T.step _))
    (by simpa using T.next (j-1)) (T.injY.ne hn) (T.here _) (T.injY.ne (T.step j).symm)


end Loop

end Diagram

end RankCompetition.NR01.Gale.Flag
