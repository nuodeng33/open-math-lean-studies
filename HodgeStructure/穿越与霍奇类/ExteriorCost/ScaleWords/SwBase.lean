import Mathlib.Algebra.Module.End
import Mathlib.Algebra.Module.Rat
import Mathlib.Tactic.Module
import Mathlib.Tactic.NoncommRing

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]

def ad (a : Module.End K V) : Module.End K (Module.End K V) where
  toFun x := a*x-x*a
  map_add' x y := by rw [mul_add,add_mul]; abel
  map_smul' r x := by rw [mul_smul_comm,smul_mul_assoc,← smul_sub]; rfl

theorem ad_apply (a x : Module.End K V) : ad a x = a*x-x*a := rfl

theorem ad_mul (a x y : Module.End K V) :
    ad a (x*y) = ad a x * y + x * ad a y := by
  rw [ad_apply,ad_apply,ad_apply]; noncomm_ring

def Pure (a : Module.End K V) (n : ℕ) (x : Module.End K V) :=
  ad a x = (n:K) • x

inductive High (a : Module.End K V) (m : ℕ) : Module.End K V → Prop
  | zero : High a m 0
  | term {i : ℕ} {x : Module.End K V} (h : m ≤ i) (p : Pure a i x) : High a m x
  | add {x y : Module.End K V} (l : High a m x) (r : High a m y) : High a m (x+y)
  | scale {x : Module.End K V} (c : K) (l : High a m x) : High a m (c • x)

end ScaleWords
