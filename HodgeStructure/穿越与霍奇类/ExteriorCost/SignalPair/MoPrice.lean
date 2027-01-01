import MoWindow
import Mathlib.Algebra.Order.Ring.Abs

namespace SignalPair
open Finset
variable {I : Type} [Fintype I] {A B : I → I → ℤ} {J h r : ℤ}
  {x y c : I → ℤ} {v : ℤ}

def Balanced (A B : I → I → ℤ) (x y : I → ℤ) (v : ℤ) :=
  ∀ i, readout A B x y i + v = 0 ∧ readout A B y x i + v = 0

theorem constant (H : Rows A B h J) (e : Balanced A B x y v) (i : I) :
    J*x i = -v ∧ J*y i = -v := by
  let f := fun i => J*x i + v
  let g := fun i => J*y i + v
  have aux (u w : I → ℤ) (k : I) :
      readout A B (fun j => J*u j + v) (fun j => J*w j + v) k =
      J * readout A B u w k + v*J := by
    conv => rhs; rhs; rw [← H.2.1 k]
    simp only [readout,mul_sum,← sum_add_distrib]
    apply sum_congr rfl
    intro j _
    ring
  have hf : ∀ k, readout A B f g k = 0 := by
    intro k
    rw [aux]
    rw [mul_comm v J, ← mul_add, (e k).1, mul_zero]
  have hg : ∀ k, readout A B g f k = 0 := by
    intro k
    rw [aux]
    rw [mul_comm v J, ← mul_add, (e k).2, mul_zero]
  obtain ⟨a,b⟩ := H.2.2.2 f g hf hg i
  unfold f at a
  unfold g at b
  omega

def Excess (A B : I → I → ℤ) (s : ℤ) : Prop :=
  ∃ x y v, Balanced A B x y v ∧ |v| ≤ s ∧ v ≠ 0

theorem threshold [Nonempty I] (H : Rows A B h J) {s : ℤ} :
    Excess A B s ↔ |J| ≤ s := by
  constructor
  · rintro ⟨x,y,v,e,b,nv⟩
    obtain ⟨i⟩ := ‹Nonempty I›
    have f := (constant H e i).1
    have n : 1 ≤ |x i| := by
      by_contra nr
      rw [abs_eq_max_neg] at nr
      rw [show x i = 0 by omega, mul_zero] at f
      omega
    calc
      _ ≤ |J| * |x i| := le_mul_of_one_le_right (abs_nonneg _) n
      _ ≤ s := by rw [← abs_mul, f, abs_neg]; exact b
  · intro sJ
    refine ⟨fun _ => 1,fun _ => 1,-J,?_,by simpa using sJ, neg_ne_zero.mpr H.2.2.1⟩
    intro i
    simp [readout,H.2.1 i]

def price (h : ℤ) (x y : I → ℤ) (v : ℤ) :=
  h*(∑ i, (|x i|+|y i|)) + |v|

theorem exact_price [Nonempty I] (H : Rows A B h J) (g : Gives A B x y c v) (sc : Sgn c) :
    price h x y v = h*Fintype.card I + |J|/2 := by
  have f i := (fixed_signs H g sc i).1
  obtain ⟨i⟩ := ‹Nonempty I›
  have e := (fixed_signs H g sc i).2.2
  simp [price,f,e]

end SignalPair
