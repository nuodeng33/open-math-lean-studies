module

public import LogRank.FrontierWitness

/-! The exact squares exist at every individual dyadic length up to twice the integer square root minus logarithmic slack. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

theorem interval (hn : 0 < n)
    (hd : n+34000*(height (detCommComplexity f)+12) ≤ 2*Nat.sqrt (detCommComplexity f)) :
    ∃ (l : Fin (2^n) ↪ X) (e : Fin (2^n) ↪ Y),
      detCommComplexity (fun i j => f (l i) (e j)) = n+1 := by
  apply witness hn
  let D := detCommComplexity f
  have he := Nat.sqrt_le D
  have hh : n+34000*(height D+12) ≤ 2*D.sqrt := hd
  have hx := Nat.mul_self_le_mul_self hh
  have hp : n ≤ D := by
    have hz := Nat.mul_le_mul_right D.sqrt (show 2 ≤ D.sqrt by omega)
    omega
  have hw := Nat.mul_le_mul_left (68000*n)
    (Nat.add_le_add_right (height_mono hp) 12)
  change n^2+68000*n*(height n+12) < 4*D
  nlinarith only [he,hx,hw,Nat.zero_le (height D),Nat.zero_le (height D^2)]

end LogRank.Frontier
