import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Algebra.Module.Prod
import Mathlib.Data.Fintype.Option
import Mathlib.Tactic.Ring
import Mathlib.Algebra.BigOperators.Pi

/-! Add two labels and use one earlier label to correct the quadratic
value of the sum. No division, including in even characteristic. -/

namespace IsoInsert
open Finset
noncomputable section

abbrev Plane (M R : Type*) := M × R × R
abbrev Bigger (I : Type*) := Option (Option I)

variable {I M R : Type*} [CommRing R] [AddCommGroup M] [Module R M]

def quad (Q : M → R) (x : Plane M R) := Q x.1 + x.2.1*x.2.2

def polar (B : M → M → R) (x y : Plane M R) :=
  B x.1 y.1 + x.2.1*y.2.2 + x.2.2*y.2.1

def Dual [DecidableEq I] (B : M → M → R) (v w : I → M) :=
  ∀ i j, B (v i) (w j) = if i = j then 1 else 0

variable [DecidableEq I]

def extend (v : I → M) (a : I) (t : R) : Bigger I → Plane M R
  | none => (0,1,0)
  | some none => (0,0,1)
  | some (some i) => (v i, if i = a then -t else 0, 0)

def probe (w : I → M) (a : I) (t : R) : Bigger I → Plane M R
  | none => (t • w a,0,1)
  | some none => (0,1,0)
  | some (some i) => (w i,0,0)

variable {v w : I → M} {Q : M → R} {B : M → M → R}

theorem preserved (h : Dual B v w) (hz : ∀ x, B x 0 = 0) (hr : ∀ x, B 0 x = 0)
    (hm : ∀ x y (z : R), B x (z • y) = z * B x y) (a : I) (t : R) :
    Dual (polar B) (extend v a t) (probe w a t) := by
  rintro (_|(_|i)) (_|(_|j)) <;> simp [polar,extend,probe,hz,hr,hm,h _ _]
  split <;> simp

omit [Module R M] in
theorem each (hz : Q 0 = 0) (hv : ∀ i, Q (v i) = 0) (a : I) (t : R)
    (i : Bigger I) : quad Q (extend v a t i) = 0 := by
  rcases i with _|(_|i) <;> simp [quad,extend,hz,hv]

variable [Fintype I]

omit [Module R M] in
theorem extended_sum (v : I → M) (a : I) (t : R) :
    (∑ i, extend v a t i) = ((∑ i, v i), 1-t, 1) := by
  rw [Fintype.sum_option,Fintype.sum_option]
  apply Prod.ext
  · simp [extend,Prod.fst_sum]
  · apply Prod.ext
    · simp [extend,sub_eq_add_neg,Prod.fst_sum,Prod.snd_sum]
    · simp [extend,Prod.snd_sum]

omit [Module R M] in
theorem sum_zero (v : I → M) (a : I) (Q : M → R) :
    quad Q (∑ i, extend v a (1+Q (∑ j, v j)) i) = 0 := by
  rw [extended_sum]
  unfold quad
  simp

end
end IsoInsert
