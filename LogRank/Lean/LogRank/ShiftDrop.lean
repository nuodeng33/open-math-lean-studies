module

public import LogRank.ShiftTree
public import Mathlib.Algebra.MvPolynomial.NoZeroDivisors
public import Mathlib.Data.ZMod.Basic

/-! Passing from ordinary total degree to a lower-degree first difference. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open MvPolynomial
variable {σ K : Type} [Field K]

private theorem bound_piece {p q : MvPolynomial σ K} (h : Disjoint p.support q.support) :
    p.totalDegree ≤ (p+q).totalDegree := by
  apply totalDegree_le_of_support_subset
  intro a ha
  exact support_sdiff_support_subset_support_add p q
    (Finset.mem_sdiff.mpr ⟨ha,Finset.disjoint_left.mp h ha⟩)

/-- A genuine finite difference of a polynomial over a field, before restriction
to any set of points. -/
theorem poly_difference (v : σ → K) (p : MvPolynomial σ K) :
    ∃ q : MvPolynomial σ K, (q = 0 ∨ q.totalDegree < p.totalDegree) ∧
      ∀ z, MvPolynomial.eval z q = MvPolynomial.eval (z+v) p - MvPolynomial.eval z p := by
  induction p using MvPolynomial.induction_on'' with
  | C t => exact ⟨0,Or.inl rfl,by simp⟩
  | monomial_add a b f hn hb hf hm =>
    have hd := disjoint_support_monomial (p := f) hn hb
    have hl := bound_piece hd
    have hr := bound_piece hd.symm
    rw [add_comm f] at hr
    obtain ⟨q,hq,he⟩ := hm
    obtain ⟨r,hr',he'⟩ := hf
    refine ⟨q+r,?_,?_⟩
    · by_cases hz : (monomial a b + f).totalDegree = 0
      · have h₁ : q = 0 := hq.resolve_right (by omega)
        have h₂ : r = 0 := hr'.resolve_right (by omega)
        exact Or.inl (by rw [h₁,h₂,add_zero])
      right
      apply (totalDegree_add q r).trans_lt
      apply max_lt
      · rcases hq with rfl|h
        · rw [totalDegree_zero]; omega
        exact h.trans_le hl
      rcases hr' with rfl|h
      · rw [totalDegree_zero]; omega
      exact h.trans_le hr
    intro z
    rw [map_add,he,he',map_add,map_add]
    ring
  | mul_X p j ih =>
    by_cases h : p = 0
    · exact ⟨0,Or.inl rfl,by simp [h]⟩
    obtain ⟨q,hq,he⟩ := ih
    refine ⟨q*(MvPolynomial.X j + C (v j)) + p*C (v j),Or.inr ?_,?_⟩
    · rw [totalDegree_mul_of_isDomain h (X_ne_zero _),totalDegree_X]
      apply (totalDegree_add _ _).trans_lt
      apply max_lt
      · rcases hq with rfl|h'
        · simp
        apply (totalDegree_mul _ _).trans_lt
        have hb := totalDegree_add (MvPolynomial.X j) (C (v j))
        rw [totalDegree_X,totalDegree_C] at hb
        omega
      apply (totalDegree_mul _ _).trans_lt
      rw [totalDegree_C]; omega
    intro z
    simp only [map_add,map_mul,eval_X,eval_C,Pi.add_apply,he]
    ring

end LogRank.Translates
