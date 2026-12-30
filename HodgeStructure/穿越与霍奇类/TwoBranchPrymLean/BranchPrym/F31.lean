import BranchPrym.Plane

namespace BranchPrym
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

def q31points : List Point := [
  ⟨1,0,0⟩,
  ⟨1,0,1⟩,
  ⟨1,1,16⟩,
  ⟨1,1,30⟩,
  ⟨1,2,17⟩,
  ⟨1,3,3⟩,
  ⟨1,5,2⟩,
  ⟨1,5,4⟩,
  ⟨1,5,15⟩,
  ⟨1,7,9⟩,
  ⟨1,13,6⟩,
  ⟨1,14,20⟩,
  ⟨1,15,17⟩,
  ⟨1,16,30⟩,
  ⟨1,19,25⟩,
  ⟨1,20,6⟩,
  ⟨1,20,19⟩,
  ⟨1,20,20⟩,
  ⟨1,22,20⟩,
  ⟨1,22,21⟩,
  ⟨1,22,26⟩,
  ⟨1,23,23⟩,
  ⟨1,25,18⟩,
  ⟨1,25,28⟩,
  ⟨1,26,19⟩,
  ⟨1,27,20⟩]

def q31rows : List Row := [
  (1,⟨1,11,4,15,1,5,20,23⟩),
  (3,⟨12,18,0,30,3,4,21,23⟩),
  (2,⟨23,14,0,18,5,13,13,19⟩),
  (4,⟨11,23,1,5,6,15,19,23⟩),
  (2,⟨26,8,1,20,7,7,10,13⟩),
  (3,⟨26,4,0,16,3,8,11,19⟩),
  (4,⟨0,28,1,14,0,11,12,22⟩),
  (4,⟨24,1,0,29,10,22,24,25⟩),
  (2,⟨8,13,4,2,12,13,17,17⟩),
  (4,⟨5,19,3,21,13,14,18,18⟩),
  (2,⟨12,5,2,9,11,13,16,16⟩),
  (4,⟨1,29,0,1,1,3,10,14⟩),
  (2,⟨0,16,1,3,0,2,14,23⟩),
  (4,⟨0,1,0,29,0,5,17,21⟩),
  (4,⟨4,12,1,30,2,2,6,18⟩),
  (4,⟨11,19,0,21,3,12,16,20⟩),
  (1,⟨24,23,1,5,2,8,8,16⟩),
  (1,⟨27,26,2,1,4,6,14,17⟩),
  (4,⟨30,28,3,14,8,9,20,21⟩),
  (3,⟨3,13,1,2,2,21,22,22⟩),
  (2,⟨15,27,3,12,5,12,12,18⟩)]

theorem q31data : pointsOK 31 q31points = true ∧
    linesOK 31 5 2 q31points q31rows = true := by decide +kernel

def q31divisor : List Nat := [0,14,23,1,10,14]

theorem q31fibre : rational 31 = 28 ∧
    canonical 31 5 2 q31points
      ⟨0,16,1,3,2,0,14,23⟩ ⟨1,29,0,1,3,1,10,14⟩ = true := by decide +kernel

theorem q31combination : cert 5 (target 5 4 q31divisor) (List.range 26) q31rows 3 = true := by decide +kernel

attribute [local instance] Lean.Grind.Semiring.natCast
theorem q31derivative {R : Type} [Lean.Grind.CommRing R] (x : Nat → R) (b : R)
    (hp : (Nat.cast 5 : R)=0) (h : fits x b (List.range 26) q31rows) :
    ev x (target 5 4 q31divisor) (List.range 26) = Nat.cast 3 :=
  certificate 5 _ _ _ _ x b hp q31combination h

end BranchPrym
