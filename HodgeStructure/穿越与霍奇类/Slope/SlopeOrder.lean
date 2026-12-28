import SlopeLine
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.LinearAlgebra.Dimension.Finite
import Mathlib.RingTheory.IntegralClosure.IsIntegral.Basic

open Finset
open scoped Classical
noncomputable section
namespace PoleSequence

open PowerSeries

variable {K : Type*} [Field K]

/-- An integral order on the nonzero field elements, trivial on
differences of distinct natural numbers. The value at zero is unused. -/
structure OrderFn (K : Type*) [Field K] where
  ord : K → ℤ
  mul : ∀ {x y}, x ≠ 0 → y ≠ 0 → ord (x*y) = ord x + ord y
  add : ∀ {x y}, x ≠ 0 → y ≠ 0 → x+y ≠ 0 → min (ord x) (ord y) ≤ ord (x+y)
  constants : ∀ {m n : ℕ}, m ≠ n → ord ((m:K)-n) = 0

namespace OrderFn
variable (g : OrderFn K) {a b : ℤ} {x y : K}

def ge (a : ℤ) (x : K) := x ≠ 0 → a ≤ g.ord x

def pole (x : K) := if x = 0 then 0 else (-g.ord x).toNat
def poles (f : K⟦X⟧) (n : ℕ) := g.pole (coeff n f)

theorem ge_zero (a : ℤ) : g.ge a 0 := fun h => (h rfl).elim

theorem ge_down (h : g.ge a x) (e : b ≤ a) : g.ge b x := fun hx => e.trans (h hx)

theorem ge_sum {ι : Type*} {s : Finset ι} {f : ι → K}
    (h : ∀ i ∈ s, g.ge a (f i)) : g.ge a (∑ i ∈ s, f i) := by
  induction s using Finset.induction_on with
  | empty => rw [sum_empty]; exact g.ge_zero a
  | @insert i s hi ih =>
    rw [sum_insert hi]
    have h₁ := h i (mem_insert_self i s)
    have h₂ := ih (fun j hj => h j (mem_insert_of_mem hj))
    by_cases hx : f i = 0
    · rwa [hx,zero_add]
    by_cases hy : ∑ j ∈ s, f j = 0
    · rwa [hy,add_zero]
    exact fun hz => (le_min (h₁ hx) (h₂ hy)).trans (g.add hx hy hz)

theorem plus (h : g.ge a x) (k : g.ge a y) : g.ge a (x+y) := by
  by_cases hx : x = 0
  · rwa [hx,zero_add]
  by_cases hy : y = 0
  · rwa [hy,add_zero]
  exact fun hz => (le_min (h hx) (k hy)).trans (g.add hx hy hz)

theorem times (h : g.ge a x) (k : g.ge b y) : g.ge (a+b) (x*y) := by
  intro he
  obtain ⟨hx,hy⟩ := mul_ne_zero_iff.mp he
  rw [g.mul hx hy]
  exact add_le_add (h hx) (k hy)

theorem const (n : ℕ) : g.ge 0 (n : K) := by
  intro hn
  have he : n ≠ 0 := by intro ht; rw [ht,Nat.cast_zero] at hn; contradiction
  exact le_of_eq (by simpa using (g.constants he).symm)

theorem one : g.ord 1 = 0 := by simpa using g.constants (by decide : 1 ≠ 0)

theorem minus {n : ℤ} (h : g.ge n x) : g.ge n (-x) := by
  have hv : g.ord (-1) = 0 := by simpa using g.constants (by decide : 0 ≠ 1)
  have hm : g.ge 0 (-1) := fun _ => hv.ge
  simpa using g.times hm h

theorem floor (x : K) : g.ge (-(g.pole x:ℤ)) x := by
  intro hx
  rw [pole,ite_eq_right hx]
  omega

theorem active (hp : 0 < g.pole x) : x ≠ 0 ∧ g.ord x = -(g.pole x:ℤ) := by
  have h : x ≠ 0 := by intro e; simp [e,pole] at hp
  rw [pole,ite_eq_right h] at *
  exact ⟨h,by omega⟩

theorem unique_min {ι : Type*} {s : Finset ι} {f : ι → K} {j : ι}
    (hj : j ∈ s) (hp : f j ≠ 0) (he : g.ord (f j) = a)
    (hh : ∀ i ∈ s, i ≠ j → g.ge (a+1) (f i)) :
    (∑ i ∈ s, f i) ≠ 0 ∧ g.ord (∑ i ∈ s, f i) = a := by
  have hrest : g.ge (a+1) (∑ i ∈ s.erase j, f i) :=
    g.ge_sum (fun i hi => hh i (mem_of_mem_erase hi) (ne_of_mem_erase hi))
  rw [← add_sum_erase _ _ hj]
  set y := ∑ i ∈ s.erase j, f i
  have hl : g.ge a (f j + y) :=
    g.plus (fun _ => he.ge) (g.ge_down hrest (by omega))
  have hnot : ¬g.ge (a+1) (f j+y) := by
    intro h
    have hu : g.ge (a+1) (f j) := by simpa using g.plus h (g.minus hrest)
    have := hu hp
    omega
  have hn : f j+y ≠ 0 := by intro h; exact hnot (h ▸ g.ge_zero _)
  exact ⟨hn,le_antisymm (by by_contra! h;exact hnot fun _ => h) (hl hn)⟩

end OrderFn

end PoleSequence
end
