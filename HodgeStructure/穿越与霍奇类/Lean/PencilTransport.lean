import Mathlib.Tactic.Ring
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Module
import Mathlib.Algebra.Module.Basic
import Mathlib.Data.Int.Basic

/-! Several integer identities in the proof of the denominator-grid
propagation lemma.  The input pair u,w has (u,u)=(w,w)=-2, (u,w)=2.
The projection and the existence of geometric cycles are separate. -/
set_option autoImplicit false

namespace PencilTransport

section Unipotent
variable {L : Type} [AddCommGroup L]
variable (p q : L →ₗ[ℤ] ℤ) (u w : L)

def root (p : L →ₗ[ℤ] ℤ) (u x : L) : L := x + p x • u
def word (p q : L →ₗ[ℤ] ℤ) (u w : L) (x : L) := root p u (root q w x)
def skew (p q : L →ₗ[ℤ] ℤ) (u w x : L) : L := q x • u - p x • w
def tail (p q : L →ₗ[ℤ] ℤ) (u w x : L) : L := (p x+q x) • (u+w)

theorem word_formula (hpu : p u = -2) (hpw : p w = 2)
    (hqu : q u = 2) (hqw : q w = -2) (x : L) (n : ℕ) :
    (word p q u w)^[n] x =
    x + (n:ℤ) • skew p q u w x + (n:ℤ)^2 • tail p q u w x := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply', ih]
    simp only [word, root, skew, tail, map_add, map_sub, map_zsmul,
      hpu, hpw, hqu, hqw, smul_eq_mul, Nat.cast_succ]
    module

theorem word_mod_square (hpu : p u = -2) (hpw : p w = 2)
    (hqu : q u = 2) (hqw : q w = -2) (x : L) (n : ℕ) :
    ∃ y : L, (word p q u w)^[n] x - x - (n:ℤ) • skew p q u w x = (n:ℤ)^2 • y := by
  refine ⟨tail p q u w x, ?_⟩
  rw [word_formula p q u w hpu hpw hqu hqw]
  module

end Unipotent

section Edges
variable {G : Type} [AddCommGroup G]
-- Edges i to i+d in a 30-cycle, pulled back periodically to the integers.
-- The conclusion does not even require periodicity.
def Linked (E : ℤ → ℕ → G) : Prop :=
  ∀ (i : ℤ) (d e : ℕ), 1 ≤ d → d ≤ 5 → 1 ≤ e → e ≤ 5 → 6 ≤ d+e →
    E i d + E (i+d) e = 0

theorem lengths (E : ℤ → ℕ → G) (h : Linked E) (i : ℤ)
    (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 5) : E i d = E i 5 := by
  have a := h (i-5) 5 d (by decide) (by decide) hd hd' (by omega)
  have b := h (i-5) 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at a b
  exact add_left_cancel (a.trans b.symm)

theorem neighbors (E : ℤ → ℕ → G) (h : Linked E) (i : ℤ) :
    E i 5 = E (i+1) 5 := by
  have a := h (i-4) 4 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  have b := h (i-4) 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  rw [lengths E h (i-4) 4 (by decide) (by decide)] at a
  norm_num at a b
  rw [show i-4+5=i+1 by omega] at b
  exact add_left_cancel (a.trans b.symm)

theorem killed_by_two (E : ℤ → ℕ → G) (h : Linked E) (i : ℤ)
    (d : ℕ) (hd : 1 ≤ d) (hd' : d ≤ 5) : E i d + E i d = 0 := by
  rw [lengths E h i d hd hd']
  have b := h i 5 5 (by decide) (by decide) (by decide) (by decide) (by decide)
  norm_num at b
  have step : ∀ n : ℕ, E (i+n) 5 = E i 5 := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
      rw [Nat.cast_succ,← add_assoc,← neighbors E h (i+n),ih]
  simpa using (step 5 ▸ b : E i 5 + E i 5 = 0)

end Edges

/-- When the square of each lattice vector is even, the orthogonality
test for a difference of lifts works also for even denominators. -/
theorem lifts (N a u q : ℤ) (hN : N ≠ 0)
    (h : 2*a*N^2*u + N^4*(2*q) = 0) : a*u = -N^2*q := by
  have e : 2*N^2 * (a*u + N^2*q) = 0 := by linear_combination h
  have f := (mul_eq_zero.mp e).resolve_left (mul_ne_zero (by decide) (pow_ne_zero _ hN))
  rw [neg_mul]
  exact eq_neg_of_add_eq_zero_left f

end PencilTransport
