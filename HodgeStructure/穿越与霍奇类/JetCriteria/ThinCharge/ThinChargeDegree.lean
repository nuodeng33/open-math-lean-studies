import ThinChargeGrade

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

def weight (p : Packet) (u : p.X → ℤ) : (n : ℕ) → (power p n).X → ℤ
  | 0 => fun _ => 0
  | n+1 => fun x => u x.1 + weight p u n x.2

theorem graded_power {p : Packet} {u : p.X → ℤ} {l : ℤ}
    (hs : Moves u u p.S 0) (hd : Moves u u p.D l) (n : ℕ) :
    Moves (weight p u n) (weight p u n) (power p n).S 0 ∧
    Moves (weight p u n) (weight p u n) (power p n).D l := by
  induction n with
  | zero =>
    refine ⟨?_,?_⟩
    · exact moves_id (X := Unit) (fun _ => 0)
    · exact fun i j h => False.elim (h rfl)
  | succ n ih =>
    refine ⟨hs.kr ih.1, ?_⟩
    have e := hd.kr (moves_id (weight p u n))
    have e' := hs.kr ih.2
    rw [add_zero] at e
    rw [zero_add] at e'
    exact e.sum e'

end ThinCharge.Packet
