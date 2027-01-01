import SkewTopCount
import Mathlib.LinearAlgebra.Alternating.Basic

namespace SkewTop
open Equiv Equiv.Perm
variable {n : ℕ}
open Module
variable {V : Type*} [AddCommGroup V] [Module ℚ V] {B : Form V}
open Finset Function

def factors (B : Form V) (z : Sites n → V) (i : Fin n) := B (z (i,false)) (z (i,true))
def product (B : Form V) (z : Sites n → V) := ∏ i, factors B z i
def changed (B : Form V) (z : Sites n → V) (i : Fin n) (b : Bool) (u : V) :=
  if b then B (z (i,false)) u else B u (z (i,true))

theorem single_update (B : Form V) (z : Sites n → V) (i : Fin n) (b : Bool) (u : V) :
    product B (update z (i,b) u) =
      changed B z i b u * ∏ j ∈ univ.erase i, factors B z j := by
  unfold product
  rw [← mul_prod_erase _ _ (mem_univ i)]
  congr 1
  · cases b <;> simp [factors, changed]
  · refine prod_congr rfl fun j hj => ?_
    have hh := (mem_erase.mp hj).1
    simp [factors, Function.update_of_ne, hh]

theorem add_at (B : Form V) (z : Sites n → V) (a : Sites n) (x y : V) :
    product B (update z a (x+y)) = product B (update z a x) + product B (update z a y) := by
  rcases a with ⟨i,b⟩
  simp only [single_update]
  cases b <;> simp [changed, add_mul]

theorem scale_at (B : Form V) (z : Sites n → V) (a : Sites n) (c : ℚ) (x : V) :
    product B (update z a (c • x)) = c • product B (update z a x) := by
  rcases a with ⟨i,b⟩
  simp only [single_update]
  cases b <;> simp [changed, mul_assoc]

end SkewTop
