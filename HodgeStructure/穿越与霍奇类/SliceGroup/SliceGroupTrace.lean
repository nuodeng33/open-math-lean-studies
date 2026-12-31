import SliceGroupSpan
import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Fintype.Sum
import Mathlib.Tactic.Linarith

/-! A partial trace test on an orthonormal basis.
    The entries need only be nonnegative and symmetric. -/
namespace SliceGroup
variable {I J : Type*} [Fintype I] [Fintype J]
variable (e : (I ⊕ J) → (I ⊕ J) → ℝ)
open Sum

def rows (x : I ⊕ J) := ∑ y, e x y
def boxV := ∑ i : I, ∑ k : I, e (inl i) (inl k)
def boxR := ∑ j : J, ∑ k : J, e (inr j) (inr k)

theorem trace_balance (sym : ∀ x y, e x y = e y x) :
    (∑ i : I, rows e (inl i)) - (∑ j : J, rows e (inr j)) = boxV e - boxR e := by
  unfold rows boxV boxR
  simp only [Fintype.sum_sum_type,Finset.sum_add_distrib]
  have h : (∑ i : I, ∑ j : J, e (inl i) (inr j)) = ∑ j : J, ∑ i : I, e (inr j) (inl i) := by
    rw [Finset.sum_comm]
    exact Finset.sum_congr rfl fun j _ => Finset.sum_congr rfl fun i _ => sym _ _
  rw [h]
  ring

theorem trace_bound (hn : ∀ x y, 0 ≤ e x y) (sym : ∀ x y, e x y = e y x)
    (l u : ℝ) (low : ∀ i : I, l ≤ rows e (inl i)) (high : ∀ j : J, rows e (inr j) ≤ u) :
    (Fintype.card I : ℝ) * l - (Fintype.card J : ℝ) * u ≤ boxV e := by
  have a : (Fintype.card I : ℝ) * l ≤ ∑ i : I, rows e (inl i) := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun i _ => low i
  have b : (∑ j : J, rows e (inr j)) ≤ (Fintype.card J : ℝ) * u := by
    simpa using Finset.sum_le_sum (s:=Finset.univ) fun j _ => high j
  have c : 0 ≤ boxR e :=
    Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => hn _ _
  linarith only [a,b,c,trace_balance e sym]

theorem propagate_zero (hn : ∀ x y, 0 ≤ e x y) (sym : ∀ x y, e x y = e y x)
    (hh : Fintype.card J < Fintype.card I)
    (kill : ∀ i k : I, e (inl i) (inl k) = 0)
    (z : ℝ) (h : ∀ x, rows e x = z) : ∀ x y, e x y = 0 := by
  have w := trace_bound e hn sym z z (fun i => (h (inl i)).ge) (fun j => (h (inr j)).le)
  have hh' : (Fintype.card J : ℝ) < Fintype.card I := by exact_mod_cast hh
  have hz : boxV e = 0 := by simp [boxV,kill]
  have hz' : z ≤ 0 := by
    by_contra! hp
    have := mul_lt_mul_of_pos_right hh' hp
    linarith only [w,hz,this]
  intro x y
  have he : e x y ≤ rows e x := Finset.single_le_sum (fun k _ => hn x k) (Finset.mem_univ y)
  exact le_antisymm (he.trans ((h x).le.trans hz')) (hn x y)

end SliceGroup
