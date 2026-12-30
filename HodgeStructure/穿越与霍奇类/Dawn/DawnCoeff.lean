import DawnRing
import Mathlib.Tactic.LinearCombination

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h : ℕ}

def actionPoly (b : Bool) : ℤ[X] := if b then 3*(2-X) else 9

theorem pulse_action (b : Bool) (v : shell h) (j : ZMod h) :
    (v*pulse h (actionPoly b)).coeff j = tiltAction b v.coeff j := by
  cases b
  · simp [pulse,actionPoly,tiltAction,AddMonoidAlgebra.coeff_mul_ofNat]; ring
  simp only [actionPoly,ite_true,map_mul,map_ofNat,map_sub,pulse_X,tiltAction]
  rw [show v*(3*(2- -drum h)) = (v*2 + v*drum h)*3 by ring]
  simp [drum_step,AddMonoidAlgebra.coeff_mul_ofNat]; ring

theorem pulse_linear (u v w : shell h) (j : ZMod h) :
    ((u-w)*2+(v-w)).coeff j = linearWord u.coeff v.coeff w.coeff j := by
  simp [linearWord,AddMonoidAlgebra.coeff_mul_ofNat]; ring

theorem pulse_eq [NeZero h] {u v w : ZMod h → ℤ} (hh : Odd h)
    (hu : shortWord u) (hv : shortWord v) (hw : shortWord w)
    (b : Bool) (he : X^h+1 ∣ (word u-word w)*((X+1)^2+actionPoly b*2)+
      (word v-word w)*actionPoly b) :
    u = w ∧ v = w := by
  obtain ⟨a,ha⟩ := he
  have hc := congrArg (pulse h) ha
  rw [map_mul _ (X^h+1),pulse_law hh,zero_mul] at hc
  simp only [map_add,map_mul,map_pow,map_sub,map_one,pulse_X,map_ofNat] at hc
  let A := pulse h (word u)
  let B := pulse h (word v)
  let C := pulse h (word w)
  have H : (A-C)*(1-drum h)^2+((A-C)*2+(B-C))*pulse h (actionPoly b) = 0 := by
    dsimp only [A,B,C]
    linear_combination hc
  apply common_word (b:=b) hh hu hv hw
  intro j
  have H' := congrArg (fun t : shell h => t.coeff j) H
  change ((A-C)*(1-drum h)^2).coeff j + (((A-C)*2+(B-C))*pulse h (actionPoly b)).coeff j = 0 at H'
  rw [drum_square,pulse_action] at H'
  simpa only [A,B,C,secondDiff,tiltAction,AddMonoidAlgebra.coeff_sub_apply,Pi.sub_apply,
    pulse_linear,linearWord,pulse_word] using H'

end
end LocalArity
