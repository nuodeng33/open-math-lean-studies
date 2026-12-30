import DawnOdd
import Mathlib.Algebra.MonoidAlgebra.Basic
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.NormNum

namespace LocalArity
open Polynomial Finset
noncomputable section
variable {h : ℕ}

abbrev shell (h : ℕ) := AddMonoidAlgebra ℤ (ZMod h)

def drum (h : ℕ) : shell h := AddMonoidAlgebra.single 1 1

def pulse (h : ℕ) : ℤ[X] →+* shell h :=
  eval₂RingHom (Int.castRingHom _) (-(drum h))

def word [NeZero h] (z : ZMod h → ℤ) : ℤ[X] :=
  ∑ j, C (z j) * (-X)^j.val

theorem pulse_X (n : ℕ) : pulse n X = -drum n := by simp [pulse]
theorem pulse_C (h : ℕ) (a : ℤ) :
    pulse h (C a) = AddMonoidAlgebra.single 0 a := by
  simp only [pulse,coe_eval₂RingHom,eval₂_C,Int.coe_castRingHom,AddMonoidAlgebra.intCast_def,
    Int.cast_id]

theorem drum_pow (h n : ℕ) :
    drum h ^ n = AddMonoidAlgebra.single (n:ZMod h) 1 := by
  simp [drum,AddMonoidAlgebra.single_pow,nsmul_eq_mul]

theorem pulse_law (hh : Odd h) : pulse h (X^h+1) = 0 := by
  rw [map_add,map_pow,map_one,pulse_X,hh.neg_pow,drum_pow,ZMod.natCast_self,
      AddMonoidAlgebra.one_def,neg_add_cancel]

theorem pulse_word [NeZero h] (z : ZMod h → ℤ) (j : ZMod h) :
    (pulse h (word z)).coeff j = z j := by
  unfold word
  simp only [map_sum,map_mul,pulse_C,map_pow,map_neg,pulse_X,neg_neg,drum_pow,
    ZMod.natCast_zmod_val,AddMonoidAlgebra.single_mul_single,zero_add,mul_one,
    AddMonoidAlgebra.coeff_sum,AddMonoidAlgebra.coeff_single]
  simp [Finsupp.single_apply]

theorem drum_step (v : shell h) (j : ZMod h) :
    (v*drum h).coeff j = v.coeff (j-1) := by
  rw [drum,AddMonoidAlgebra.coeff_mul_single_apply,mul_one,sub_eq_add_neg]

theorem drum_square (v : shell h) (j : ZMod h) :
    (v*(1-drum h)^2).coeff j = secondDiff v.coeff j := by
  rw [show v*(1-drum h)^2 = (v-v*drum h)-(v-v*drum h)*drum h by ring]
  simp only [secondDiff,AddMonoidAlgebra.coeff_sub_apply,drum_step]
  ring

end
end LocalArity
