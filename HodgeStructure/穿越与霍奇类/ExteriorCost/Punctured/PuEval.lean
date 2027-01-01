import PuStair
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.BigOperators.Group.Finset.Lemmas
import Mathlib.Tactic.Ring

noncomputable section
open Finset
namespace Punctured

variable {A I : Type} [CommRing A]

def vert (x : A) (p : ℕ) (z : ℕ → A) : A :=
  ∑ b ∈ range (p+1), (-x)^b * z b

def twist (x : A) (v : ℕ → A) (q : ℕ) : A :=
  x * v q + if q = 0 then 0 else v (q-1)

theorem vert_twist (x : A) (v : ℕ → A) (p : ℕ) :
    vert x p (twist x v) = (-x)^p * x * v p := by
  induction p with
  | zero => simp [vert,twist]
  | succ p ih =>
    unfold vert at ih ⊢
    rw [sum_range_succ,ih]
    simp only [twist, Nat.succ_ne_zero, ite_false, Nat.add_sub_cancel]
    ring

theorem vert_sum (x : A) (p : ℕ) (s : Finset I) (z : I → ℕ → A)
    (k : I → A) (g : ℕ → A) :
    vert x p (fun b => (∑ i ∈ s, k i * z i b) + g b) =
     (∑ i ∈ s, k i * vert x p (z i)) + vert x p g := by
  unfold vert
  simp only [mul_add, sum_add_distrib, mul_sum]
  congr 1
  rw [sum_comm]
  apply sum_congr rfl
  intro i _
  apply sum_congr rfl
  intro b _
  ring

theorem vert_read (x u : A) (p : ℕ) (s : Finset I) (z : I → ℕ → A)
    (k : I → ℤ) (v : ℕ → A) (hp : v p = 0)
    (eq : ∀ b ≤ p, (if b = 0 then u else 0) =
       (∑ i ∈ s, (k i : A) * z i b) + twist x v b) :
    u = ∑ i ∈ s, (k i : A) * vert x p (z i) := by
  have vl : vert x p (fun b => if b = 0 then u else 0) = u := by
    simp [vert,mul_ite]
  have e : vert x p (fun b => if b = 0 then u else 0) =
      vert x p (fun b => (∑ i ∈ s, (k i : A) * z i b) + twist x v b) := by
    apply sum_congr rfl
    intro b hb
    exact congrArg ((-x)^b * ·) (eq b (Nat.lt_succ_iff.mp (mem_range.mp hb)))
  rw [vl,vert_sum x p s z (fun i => (k i : A)),vert_twist,hp,mul_zero,add_zero] at e
  exact e

end Punctured
