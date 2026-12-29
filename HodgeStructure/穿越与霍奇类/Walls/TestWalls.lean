import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Data.Fintype.Basic
import Mathlib.Tactic.DeriveFintype

namespace FourTests

inductive Wall where
  | a | b | c | d
  deriving Fintype, DecidableEq

open Wall

/-- Four nonnegative integer numerators at a fixed common denominator. -/
structure Row (H : ℤ) where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ
  ha : 0 ≤ a
  hb : 0 ≤ b
  hc : 0 ≤ c
  hd : 0 ≤ d
  total : a + b + c + d = H

variable {H E : ℤ}

def A (w : Row H) : Wall → ℤ
  | .a => 6 * w.a
  | .b => 6 * w.a - H
  | .c => 6 * w.a - 2 * H
  | .d => 6 * w.a - 6 * w.b

def B (w : Row H) : Wall → ℤ
  | .a => 6 * w.c
  | .b => 6 * w.c - 3 * w.b
  | .c => 6 * w.c - 6 * w.b
  | .d => 6 * w.c - H

def cost (w : Row H) (h : Wall) (u v : ℤ) := A w h * u + B w h * v

def Pass (w p : Row H) (E : ℤ) : Prop :=
  ∀ h : Wall, ∀ u v : ℤ, |u| + |v| ≤ E →
    cost w h u v ≤ 0 ∨ cost p h u v ≤ 0

theorem Pass.flip {w p : Row H} (h : Pass w p E) : Pass p w E :=
  fun j u v h' => (h j u v h').symm

theorem Pass.mono {w p : Row H} {E' : ℤ} (h : Pass w p E) (he : E' ≤ E) :
    Pass w p E' := fun j u v h' => h j u v (h'.trans he)

theorem max_size (w p : Row H) (h : Wall) :
    |B p h - B w h| + |A p h - A w h| ≤ 12 * H := by
  have hw := w.total
  have hp := p.total
  have hw1 := w.ha
  have hw2 := w.hb
  have hw3 := w.hc
  have hw4 := w.hd
  have hp1 := p.ha
  have hp2 := p.hb
  have hp3 := p.hc
  have hp4 := p.hd
  cases h <;> simp only [A, B, abs_eq_max_neg] <;> omega

theorem normal (w p : Row H) (h : Wall) : ∃ u v : ℤ,
    3*u = B p h - B w h ∧ 3*v = A w h - A p h ∧ |u| + |v| ≤ 4*H := by
  have hm := max_size w p h
  have h1 : 3 ∣ B p h - B w h := by cases h <;> simp only [B] <;> omega
  have h2 : 3 ∣ A w h - A p h := by cases h <;> simp only [A] <;> omega
  obtain ⟨u, hu⟩ := h1
  obtain ⟨v, hv⟩ := h2
  refine ⟨u, v, hu.symm, hv.symm, ?_⟩
  rw [hu, abs_sub_comm (A p h), hv] at hm
  simp only [abs_eq_max_neg] at hm ⊢
  omega

theorem through {w p : Row H} (ok : Pass w p (4*H)) (h : Wall) :
    A w h * B p h - B w h * A p h = 0 := by
  obtain ⟨u,v,hu,hv,hm⟩ := normal w p h
  have h0 := ok h u v hm
  have h1 := ok h (-u) (-v) (by simpa using hm)
  have h2 : cost w h u v = cost p h u v := by
    unfold cost
    linear_combination v*hu - u*hv
  simp only [cost, mul_neg] at h0 h1 h2
  have he : A w h * u + B w h * v = 0 := by omega
  linear_combination -A w h * hu - B w h * hv + 3 * he

end FourTests
