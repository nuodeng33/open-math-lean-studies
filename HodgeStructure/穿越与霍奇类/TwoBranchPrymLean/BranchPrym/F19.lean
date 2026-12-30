import BranchPrym.Plane

namespace BranchPrym
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000

def q19points : List Point := [
  ⟨1,0,0⟩,
  ⟨1,0,1⟩,
  ⟨1,1,10⟩,
  ⟨1,1,18⟩,
  ⟨1,2,2⟩,
  ⟨1,5,9⟩,
  ⟨1,5,10⟩,
  ⟨1,5,11⟩,
  ⟨1,6,16⟩,
  ⟨1,9,3⟩,
  ⟨1,9,11⟩,
  ⟨1,9,17⟩,
  ⟨1,10,17⟩,
  ⟨1,11,14⟩,
  ⟨1,13,14⟩,
  ⟨1,14,16⟩,
  ⟨1,15,9⟩,
  ⟨1,16,13⟩,
  ⟨1,17,1⟩,
  ⟨1,18,7⟩,
  ⟨1,18,13⟩,
  ⟨0,1,6⟩]

def q19rows : List Row := [
  (2,⟨1,13,2,2,1,5,12,19⟩),
  (2,⟨3,9,0,15,4,6,12,20⟩),
  (2,⟨1,17,0,1,1,3,6,16⟩),
  (1,⟨18,11,1,2,2,4,9,19⟩),
  (2,⟨5,5,1,6,2,7,8,12⟩),
  (2,⟨0,4,1,18,0,11,14,14⟩),
  (1,⟨0,2,2,8,0,6,17,17⟩),
  (2,⟨17,10,0,11,6,14,19,19⟩),
  (2,⟨12,15,0,5,7,7,16,18⟩),
  (1,⟨14,13,0,2,4,8,11,17⟩),
  (1,⟨6,12,0,1,3,5,18,20⟩)]

theorem q19data : pointsOK 19 q19points = true ∧
    linesOK 19 3 7 q19points q19rows = true := by decide +kernel

def q19divisor : List Nat := [4,9,19,1,6,16]

theorem q19fibre : rational 19 = 24 ∧
    canonical 19 3 7 q19points
      ⟨18,11,1,2,2,4,9,19⟩ ⟨1,17,0,1,3,1,6,16⟩ = true := by decide +kernel

theorem q19combination : cert 3 (target 3 2 q19divisor) (List.range 22) q19rows 2 = true := by decide +kernel

attribute [local instance] Lean.Grind.Semiring.natCast
theorem q19derivative {R : Type} [Lean.Grind.CommRing R] (x : Nat → R) (b : R)
    (hp : (Nat.cast 3 : R)=0) (h : fits x b (List.range 22) q19rows) :
    ev x (target 3 2 q19divisor) (List.range 22) = Nat.cast 2 :=
  certificate 3 _ _ _ _ x b hp q19combination h

end BranchPrym
