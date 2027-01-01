import Mathlib.Tactic.Ring

namespace OrbitArc

inductive Sheet where
  | I | II | III
  deriving DecidableEq
open Sheet

def around : Sheet → Sheet
  | I => II | II => III | III => I

def cut : Sheet → Sheet
  | I => II | II => I | III => III

def count : Sheet → Int
  | I => 1 | _ => 0

def pass (s : Sheet) :=
  count s - count (around s) + count (cut (around s)) -
        count (around (cut (around s)))

theorem endSheets :
    (around (cut (around I))=II) ∧ (around (cut (around II))=I) := by decide

theorem crossings :
    pass I - pass II = 3 ∧ 2*(pass I-pass II)=6 := by decide

variable {K : Type*} [Field K]

theorem consecutive (b : Nat → K) (nz : ∀ j, b j ≠ 0)
    (n : Nat) (adj : ∀ i<2*n, b i * b (i+1) = b 0 * b 1) :
    b (2*n)=b 0 := by
  induction n with
  | zero => rfl
  | succ n ih =>
    have a := adj (2*n) (by omega)
    have d := adj (2*n+1) (by omega)
    have h : b (2*n+1) * b (2*(n+1)) = b (2*n+1) * b (2*n) := by
      rw [show 2*(n+1)=2*n+1+1 by omega,d, mul_comm (b (2*n+1)),a]
    exact (mul_left_cancel₀ (nz _) h).trans (ih (fun i hi => adj i (by omega)))

theorem noJoint [NeZero (2 : K)] (b : Nat → K) (nz : ∀ j, b j ≠ 0)
    (n : Nat) (adj : ∀ i<2*n, b i * b (i+1) = b 0 * b 1)
    (l c : K) (lc : l ≠ 0)
    (start : l = 2*(c*b (2*n))) (finish : l = -(2*(c*b 0))) : False := by
  rw [consecutive b nz n adj] at start
  have h : l = -l := finish.trans (congrArg Neg.neg start.symm)
  have e : (2:K)*l=0 := by rw [two_mul,←eq_neg_iff_add_eq_zero]; exact h
  exact lc ((mul_eq_zero.mp e).resolve_left two_ne_zero)

end OrbitArc