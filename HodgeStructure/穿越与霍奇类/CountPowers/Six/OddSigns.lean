import Mathlib.Algebra.BigOperators.Group.Multiset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Multiset.FinsetOps
import Mathlib.Data.Int.Basic
import Mathlib.Tactic.Ring

namespace SixRows

variable {G I : Type*} [Group G]

structure Binary (G : Type*) [Group G] where
  read : G → ℤ
  choices : ∀ g, read g = 1 ∨ read g = -1
  mult : ∀ g h, read (g*h) = read g * read h

def Distinct (χ : I → Binary G) : Prop :=
  ∀ i j, i ≠ j → ∃ g, (χ i).read g ≠ (χ j).read g

def AllOdd (χ : I → Binary G) : Prop :=
  ∃ c, ∀ i, (χ i).read c = -1

variable [Fintype G]

theorem shiftSum (f : G → ℤ) (a : G) (h : ∀ g, f (a*g) = - f g) : ∑ g, f g = 0 := by
  have e : ∑ g, f (a*g) = ∑ g, f g := Equiv.sum_comp (Equiv.mulLeft a) f
  rw [show ∑ g, f (a*g) = -∑ g, f g by simp only [h,Finset.sum_neg_distrib]] at e
  omega

theorem orthogonal (a b : Binary G) (ne : ∃ g, a.read g ≠ b.read g) :
    ∑ g, a.read g * b.read g = 0 := by
  obtain ⟨g,hg⟩ := ne
  apply shiftSum _ g
  intro h
  rw [a.mult,b.mult,mul_mul_mul_comm]
  have hh : a.read g * b.read g = -1 := by
    rcases a.choices g with ha|ha <;> rcases b.choices g with hb|hb <;> rw [ha,hb] <;>
      first | rfl | omega
  rw [hh,neg_one_mul]

theorem diagonal (a : Binary G) :
    ∑ g, a.read g * a.read g = (Fintype.card G : ℤ) := by
  have one (g : G) : a.read g * a.read g = 1 := by
    rcases a.choices g with e|e <;> rw [e] <;> rfl
  simp only [one,Finset.sum_const,Finset.card_univ,nsmul_eq_mul,mul_one]

theorem single (a : Binary G) (h : ∃ g, a.read g = -1) :
    ∑ g, a.read g = 0 := by
  obtain ⟨g,hg⟩ := h
  apply shiftSum _ g
  intro h
  rw [a.mult,hg,neg_one_mul]

theorem triple {χ : I → Binary G} (h : AllOdd χ) (i j k : I) :
    ∑ g, (χ i).read g * (χ j).read g * (χ k).read g = 0 := by
  obtain ⟨c,hc⟩ := h
  apply shiftSum _ c
  intro g
  rw [(χ i).mult,(χ j).mult,(χ k).mult,hc,hc,hc]
  simp

theorem total {χ : I → Binary G} (h : Distinct χ) [Fintype I] (a : I → ℤ) (i : I) :
    ∑ g, (∑ t, a t * (χ t).read g) * (χ i).read g = a i * Fintype.card G := by
  classical
  simp only [Finset.sum_mul,mul_assoc]
  rw [Finset.sum_comm,Finset.sum_eq_single i]
  · rw [← Finset.mul_sum,diagonal]
  · intro j _ hn
    rw [← Finset.mul_sum,orthogonal _ _ (h j i hn),mul_zero]
  · simp

theorem separate {χ : I → Binary G} (h : Distinct χ) [Fintype I] (a : I → ℤ)
    (hz : ∀ g, ∑ t, a t * (χ t).read g = 0) : ∀ i, a i = 0 := by
  intro i
  have hu := total h a i
  simp only [hz,zero_mul,Finset.sum_const_zero] at hu
  have hg : 0 < Fintype.card G := Fintype.card_pos
  exact (mul_eq_zero.mp hu.symm).resolve_right (by omega)

end SixRows
