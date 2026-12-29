import TurnsZero
import Mathlib.Tactic.Ring

namespace GridTurns

variable {k : ℕ}


def val (t : Bool) : ℤ := if t then 1 else 0
def parity (n : ℤ) : Bool := decide (n % 2 = 1)

theorem parity_mark : ∀ z w : Bool, parity (val z - val w) = (z ^^ w) := by decide

theorem phase_parity (z w : Bool) (n : ℤ) (hv : n = val z - val w ∨ n = val w - val z) :
    parity n = (z ^^ w) := by
  rcases hv with rfl|rfl
  · exact parity_mark z w
  · rw [parity_mark w z,Bool.xor_comm]

def realPart (i j z w r s v : ℤ) :=
  z*w + j*z*v + i*j*v^2 + (i*w-r+s)*v

def crossReal (z z' w w' r r' s s' v : ℤ) :=
    realPart 0 0 z w r s v + realPart 1 1 z' w' r' s' v -
      realPart 0 1 z w' r s' v - realPart 1 0 z' w r' s v

theorem cross_factor (z z' w w' r r' s s' v : ℤ) :
    crossReal z z' w w' r r' s s' v = (v-(z-z'))*(v-(w-w')) := by
  unfold crossReal realPart
  ring

theorem both_cuts (z z' w w' r r' s s' : ℤ) :
    crossReal z z' w w' r r' s s' (z-z') = 0 ∧
    crossReal z z' w w' r r' s s' (w-w') = 0 := by
  rw [cross_factor,cross_factor]
  simp

theorem both_signs (z t w : Bool) (r r' s s' : ℤ) :
    let w' := other z t w
    let v := val z - val t
    let u := val w - val w'
    (crossReal (val z) (val t) (val w) (val w') r r' s s' v = 0 ∧
     crossReal (val z) (val t) (val w) (val w') r r' s s' u = 0) ∧
    parity v = (z ^^ t) ∧ parity u = (!(z ^^ t)) := by
  have h : ∀ i j a : Bool, (a ^^ other i j a) = (!(i ^^ j)) := by decide
  exact ⟨both_cuts ..,parity_mark z t,(parity_mark w _).trans (h z t w)⟩

def coefficient (e d : Bool) := (val e - 1) * val d

theorem bit_relation : ∀ e d a b : Bool, (b = true → a = true) →
    coefficient e d - coefficient (e ^^ a) (d ^^ b) =
      val e * val (d ^^ b) - val d * val (e ^^ a) := by decide

theorem off_diag (a : Cut k) (u : Word k) (i j : Fin k) (hij : i < j) :
    coefficient (u i) (u j) - coefficient (u i ^^ bit a i) (u j ^^ bit a j) =
      val (u i) * val (u j ^^ bit a j) - val (u j) * val (u i ^^ bit a i) := by
  apply bit_relation
  simp [bit]
  omega

theorem even_index : ∀ e d z w r : Bool,
    let s := patch e r z d w
    (val e * val w - val d * val z - val r + val s + val e * val d) % 2 = 0 := by
  decide

end GridTurns
