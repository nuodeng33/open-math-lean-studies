import ShellMaps

namespace RootShell
open Finset

theorem distribute (r : Row) (u : State → State → ℤ) (v : State → ℤ) :
    act r (fun a => ∑ j, u a j * v j) =
    ∑ j, act r (fun a => u a j) * v j := by
  induction r with
  | nil => simp [act]
  | cons h t ih =>
    have a (p : State → ℤ) : act (h::t) p = h.2*p h.1 + act t p := by simp [act]
    simp only [a, ih, mul_sum, add_mul, sum_add_distrib,mul_assoc]

theorem expand (r : Row) (v : State → ℤ) :
    act r v = ∑ j, act r (fun k => if k = j then 1 else 0) * v j := by
  have h := distribute r (fun i j => if i = j then 1 else 0) v
  simpa only [ite_mul,one_mul,zero_mul,sum_ite_eq,mem_univ,ite_true] using h

def applyTable (v : State → ℤ) (i : State) := act (exits i) v

theorem squareZero (v : State → ℤ) : applyTable (applyTable v) = 0 := by
  funext i
  have h : applyTable v = fun k => ∑ j, coeff k j * v j := by
    ext k
    exact expand (exits k) v
  have q : ∀ j, act (exits i) (fun k => coeff k j) = 0 := zero i
  change act (exits i) (applyTable v) = 0
  rw [h,distribute]
  simp [q]

def next (s : Slot) := typeEdges.filterMap (fun p => if p.1 = s then some p.2 else none)
def twoSteps (s : Slot) := (next s).flatMap next
def total (f : Slot → ℕ) := ((List.finRange 48).map f).sum

set_option maxRecDepth 6000
set_option maxHeartbeats 7000000

theorem paths : total (fun i => (twoSteps i).length) = 360 := by decide +kernel
theorem distinctEnds : total (fun i => (twoSteps i).dedup.length) = 188 := by decide +kernel
theorem equationsCount :
    total (fun i => (twoSteps i).length) - total (fun i => (twoSteps i).dedup.length) = 172 := by
  rw [paths,distinctEnds]

end RootShell
