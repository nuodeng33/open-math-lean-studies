import KSFinalRmTrace
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Max

namespace KSFinal
namespace RealPairs

variable {ι : Type*} [DecidableEq ι]

abbrev Counts (ι : Type*) := ι → ℕ

def spike (i : ι) (n : ℕ) : Counts ι := fun j => if j = i then n else 0

def Aligned (a b : Counts ι) : Prop := ∀ i, a i % 2 = b i % 2

/-- One ordinary occurrence supplies both labels at the same vertex.
Two occurrences can supply a doubled label on either side alone.
A crossing supplies opposite doubled labels at different vertices. -/
inductive Uses : Counts ι → Counts ι → ℕ → ℕ → Prop
  | empty : Uses 0 0 0 0
  | one (i : ι) : Uses (spike i 1) (spike i 1) 1 0
  | left (i : ι) : Uses (spike i 2) 0 2 0
  | right (i : ι) : Uses 0 (spike i 2) 2 0
  | cross {i j : ι} (h : i ≠ j) : Uses (spike i 2) (spike j 2) 2 1
  | add {a b c d : Counts ι} {r s k l : ℕ}
      (p : Uses a b r k) (q : Uses c d s l) : Uses (a+c) (b+d) (r+s) (k+l)

variable [Fintype ι]

def total (x : Counts ι) := ∑ i, x i
def separate (x y : Counts ι) := ∑ i, max (x i) (y i)
def level (x y : Counts ι) := max (total x) (total y)

omit [DecidableEq ι] in
@[simp] theorem total_zero : total (0 : Counts ι) = 0 := by simp [total]

@[simp] theorem total_spike (i : ι) (n : ℕ) : total (spike i n) = n := by
  simp [total,spike]

omit [DecidableEq ι] in
theorem total_add (x y : Counts ι) : total (x+y) = total x + total y := by
  simp [total,Finset.sum_add_distrib]

omit [DecidableEq ι] in
theorem separate_le (a b c d : Counts ι) :
    separate (a+c) (b+d) ≤ separate a b + separate c d := by
  unfold separate
  rw [← Finset.sum_add_distrib]
  apply Finset.sum_le_sum
  intro i _
  simp only [Pi.add_apply]
  omega

omit [DecidableEq ι] in
theorem separate_total (a b : Counts ι) :
    separate a b ≤ total a + total b := by
  unfold separate total
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun i _ => by omega

theorem Uses.lower {a b : Counts ι} {r k : ℕ} (p : Uses a b r k) :
    total a ≤ r ∧ total b ≤ r ∧ separate a b ≤ r + 2*k := by
  induction p with
  | empty => simp [separate]
  | one i => simp [separate,spike]
  | left i => simp [separate,spike]
  | right i => simp [separate,spike]
  | @cross i j _ =>
    have h := separate_total (spike i 2) (spike j 2)
    simp only [total_spike] at h ⊢
    omega
  | @add a b c d r s k l _ _ p q =>
    rw [total_add,total_add]
    have h := separate_le a b c d
    omega

end RealPairs
end KSFinal
