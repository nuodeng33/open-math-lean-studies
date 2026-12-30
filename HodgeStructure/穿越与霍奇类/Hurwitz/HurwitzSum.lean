import HurwitzEntry
import Mathlib.Algebra.BigOperators.Group.List.Basic

namespace Hurwitz

abbrev valid (xs : List Entry) := ∀ x ∈ xs, allowed x

def moved (xs : List Entry) := (xs.map Entry.moved).sum
def imag (xs : List Entry) := (xs.map Entry.tag).sum
def gap (xs : List Entry) := (xs.map Entry.bias).sum
def defect (xs : List Entry) := (xs.map loss).sum

theorem totals (xs : List Entry) :
   defect xs = (moved xs : ℤ) - xs.length - 3 * (imag xs : ℤ) - gap xs := by
  induction xs with
  | nil => simp [defect,moved,imag,gap]
  | cons a l h =>
    simp only [defect,moved,imag,gap,List.map_cons,List.sum_cons,
      List.length_cons,loss] at *
    omega

theorem bound (xs : List Entry) (h : valid xs) : 0 ≤ defect xs := by
  induction xs with
  | nil => simp [defect]
  | cons a l ih =>
    have top := nonnegative (h a (by simp))
    have bot := ih fun x hx => h x (List.mem_cons_of_mem _ hx)
    change 0 ≤ loss a + defect l
    omega

theorem all_zero (xs : List Entry) (h : valid xs) (e : defect xs = 0) :
    ∀ a ∈ xs, loss a = 0 := by
  induction xs with
  | nil => simp
  | cons a l ih =>
    have top := nonnegative (h a (by simp))
    have tail : valid l := fun x hx => h x (List.mem_cons_of_mem _ hx)
    have bot := bound l tail
    change loss a + defect l = 0 at e
    intro x hx
    rcases List.mem_cons.mp hx with rfl | t
    · omega
    · exact ih tail (by omega) x t

end Hurwitz
