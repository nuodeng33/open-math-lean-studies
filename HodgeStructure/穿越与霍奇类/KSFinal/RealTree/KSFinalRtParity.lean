import KSFinalRmRigidity
import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset

namespace KSFinal
namespace RealTree

open RealPairs

abbrev Par := ZMod 2
abbrev Marks (ι : Type*) := ι → ι → Par

theorem double_zero (x : Par) : x + x = 0 := by
  rw [← two_mul, show (2:Par) = 0 by decide, zero_mul]

theorem neg_self (x : Par) : -x = x := neg_eq_of_add_eq_zero_left (double_zero x)

variable {ι : Type*} [Fintype ι]

def Balanced (x : Marks ι) : Prop :=
  (∀ i, ∑ j, x i j = 0) ∧ (∀ j, ∑ i, x i j = 0)

variable [DecidableEq ι]

def delta (i u : ι) : Par := if i = u then 1 else 0
def side (i o u : ι) := delta i u + delta o u
def rect (i j o : ι) : Marks ι := fun u v => side i o u * side j o v

theorem side_sum (i o : ι) : ∑ u, side i o u = 0 := by
  simp [side,delta,Finset.sum_add_distrib,double_zero]

theorem rect_balanced (i j o : ι) : Balanced (rect i j o) := by
  constructor
  · intro u; simp [rect,← Finset.mul_sum,side_sum]
  · intro v; simp [rect,← Finset.sum_mul,side_sum]

theorem cancel_row (o : ι) (x : ι → Par) (h : ∑ i, x i = 0) (u : ι) :
    ∑ i, x i * side i o u = x u := by
  simp only [side,mul_add,Finset.sum_add_distrib,← Finset.sum_mul,h,zero_mul,add_zero]
  simp [delta]

def anchored (o : ι) (x : Marks ι) : Marks ι :=
  fun u v => ∑ i, ∑ j, x i j * rect i j o u v

theorem anchored_exact (o : ι) {x : Marks ι} (h : Balanced x) : anchored o x = x := by
  funext u v
  have row (i : ι) : (∑ j, x i j * rect i j o u v) = x i v * side i o u := by
    calc
      _ = ∑ j, x i j * side j o v * side i o u := by
        refine Finset.sum_congr rfl ?_
        intro j _
        unfold rect
        ring
      _ = _ := by rw [← Finset.sum_mul, cancel_row o _ (h.1 i)]
  unfold anchored
  simp_rw [row]
  exact cancel_row o _ (h.2 v) u

theorem anchored_coefficient (o : ι) (x : Marks ι) {u v : ι} (nu : u ≠ o) (nv : v ≠ o) :
    anchored o x u v = x u v := by
  simp [anchored,rect,side,delta,nu.symm,nv.symm]

omit [Fintype ι] in
theorem rect_degenerate (o i : ι) : rect o i o = 0 ∧ rect i o o = 0 := by
  constructor <;> funext u v <;> simp [rect,side,double_zero]

end RealTree
end KSFinal
