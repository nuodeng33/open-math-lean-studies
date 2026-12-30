import KSFinalHlColor

namespace KSFinal
noncomputable section
namespace Helly
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {a : ℕ} {ι : Type}

theorem adjacent_quad {i k : Key a} (h : Up i k ∨ Up k i) :
    ∃ S : Word, S.card=4 ∧ Build a S 1 ∧ signal a S=unit i false+unit k false := by
  rcases h with h|h
  · exact fuse h false
  rw [add_comm]
  exact fuse h false

theorem single_quad (r e : ℕ) :
    ∃ S : Word, S.card=4 ∧ Build (r+2) S 1 ∧ signal (r+2) S=spot r e :=
  ⟨gate (road r e) false,by simp [gate_eq,fork_size,atom],simple _ _,unit_read _ _⟩

theorem piece_exists (r : ℕ) (i : Tag r) :
    ∃ S : Word, S.card=4 ∧ Build (r+2) S 1 ∧ signal (r+2) S=piece r i := by
  unfold piece
  split
  · exact single_quad _ _
  split
  · exact single_quad _ _
  have h : i.val<r+2 := i.isLt
  have he := road_link r (2*i.val-1) (by omega)
  rw [show 2*i.val-1+1=2*i.val by omega] at he
  exact adjacent_quad he

theorem domino_exists (r : ℕ) (i : Fin (r+1)) :
    ∃ S : Word, S.card=4 ∧ Build (r+2) S 1 ∧ signal (r+2) S=domino r i :=
  adjacent_quad (road_link r (2*i.val) (by omega))

def Team (r : ℕ) (W : Tag r → Word) := ∀ i, (W i).card=4 ∧ Build (r+2) (W i) 1 ∧
    signal (r+2) (W i)=piece r i

theorem team_exists (r : ℕ) : ∃ W, Team r W := by
  choose W h using piece_exists r
  exact ⟨W,h⟩

end Helly
end
end KSFinal
