import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! When all available degrees are spent on distinct roots, two tests are proportional. -/
namespace Chapter10.SevenEquality
open Polynomial
open scoped Polynomial
noncomputable section
open Classical
set_option maxHeartbeats 1300000
variable {s : Finset ℝ} {p a b f g d P Q : ℝ[X]}

structure OnList (s : Finset ℝ) (P : ℝ[X]) : Prop where
  deg : P.natDegree ≤ s.card
  root : ∀ t ∈ s, P.IsRoot t

theorem root_count (hP : P ≠ 0) (h : ∀ t ∈ s, P.IsRoot t) : s.card ≤ P.natDegree := by
  have inc : s ⊆ P.roots.toFinset := fun t ht =>
    Multiset.mem_toFinset.mpr ((mem_roots hP).mpr (h t ht))
  exact (Finset.card_le_card inc).trans (P.roots.toFinset_card_le.trans (card_roots' P))

theorem OnList.top (h : OnList s P) (ne : P ≠ 0) : P.coeff s.card ≠ 0 := by
  have e := le_antisymm h.deg (root_count ne h.root)
  rw [←e]
  exact leadingCoeff_ne_zero.mpr ne

theorem OnList.simple (h : OnList s P) (ne : P ≠ 0) {x : ℝ} (hx : x ∈ s) :
    eval x (derivative P) ≠ 0 := by
  intro bad
  obtain ⟨q,eq⟩ := dvd_iff_isRoot.mpr (h.root x hx)
  have qn : q ≠ 0 := fun he => ne (by rw [eq,he,mul_zero])
  have lo := h.deg
  rw [eq,natDegree_mul (X_sub_C_ne_zero _) qn,natDegree_X_sub_C] at lo
  have roots (t : ℝ) (ht : t ∈ s) : q.IsRoot t := by
    by_cases hit : t=x
    · subst t
      simpa [IsRoot,eq,derivative_mul] using bad
    have er := h.root t ht
    rw [IsRoot,eq,eval_mul,eval_sub,eval_X,eval_C] at er
    exact (mul_eq_zero.mp er).resolve_left (sub_ne_zero.mpr hit)
  have := root_count qn roots
  omega

theorem OnList.relation (hP : OnList s P) (hQ : OnList s Q) :
    C (P.coeff s.card) * Q = C (Q.coeff s.card) * P := by
  apply sub_eq_zero.mp
  by_contra hn
  have h : OnList s (C (P.coeff s.card) * Q - C (Q.coeff s.card) * P) := by
    refine ⟨(natDegree_sub_le ..).trans (max_le ((natDegree_C_mul_le ..).trans hQ.deg)
      ((natDegree_C_mul_le ..).trans hP.deg)),?_⟩
    intro t ht
    rw [IsRoot,eval_sub,eval_mul,eval_mul,hQ.root t ht,hP.root t ht,mul_zero,mul_zero,sub_self]
  apply h.top hn
  rw [coeff_sub,coeff_C_mul,coeff_C_mul,mul_comm,sub_self]

theorem OnList.no_zero (h : OnList s (f^2 - a^2*d)) (ne : f^2 - a^2*d ≠ 0)
    {t : ℝ} (ht : t ∈ s) : eval t a ≠ 0 := by
  intro ea
  have hf := h.root t ht
  rw [IsRoot,eval_sub,eval_pow,eval_mul,eval_pow,ea] at hf
  have ez : eval t f = 0 := by simpa using hf
  apply h.simple ne ht
  simp [pow_two,derivative_mul,ez,ea]

theorem OnList.excludes (h : OnList s P) (ne : P ≠ 0) (hp : p.natDegree = 2)
    (hn : ∀ t ∈ s, eval t p ≠ 0) : ¬p ∣ P := by
  rintro ⟨q,eq⟩
  have hq : q ≠ 0 := fun hq => ne (by rw [eq,hq,mul_zero])
  have hp' : p ≠ 0 := fun hp' => ne (by rw [eq,hp',zero_mul])
  have lo := h.deg
  rw [eq,natDegree_mul hp' hq,hp] at lo
  have ht (t : ℝ) (ht : t ∈ s) : q.IsRoot t := by
    have r := h.root t ht
    rw [IsRoot,eq,eval_mul] at r
    exact (mul_eq_zero.mp r).resolve_left (hn t ht)
  have := root_count hq ht
  omega

#print axioms OnList.simple
#print axioms OnList.relation
end
end Chapter10.SevenEquality
