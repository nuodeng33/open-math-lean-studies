import Std.Tactic

namespace FermatSigns

def mass (f : Nat → Nat) : Nat → Nat
  | 0 => 0
  | n + 1 => mass f n + f n

def change (f : Nat → Bool) (i : Nat) : Nat :=
  if f (i+1) = f i then 0 else 1

def spanTwo (f : Nat → Bool) (i : Nat) : Nat :=
  if f (i+2) = f i then 0 else 1

theorem parity (f : Nat → Bool) (n : Nat) :
    mass (change f) n % 2 = if f n = f 0 then 0 else 1 := by
  induction n with
  | zero => simp [mass]
  | succ n ih =>
    rw [mass,change]
    cases h₁ : f (n+1) <;> cases h₂ : f n <;> cases h₃ : f 0 <;>
        simp [h₁,h₂,h₃] at * <;> omega

theorem one_span (f : Nat → Bool) (n : Nat) :
    spanTwo f n ≤ change f n + change f (n+1) := by
  simp only [spanTwo,change]
  split <;> split <;> split <;> first | omega | grind

end FermatSigns
