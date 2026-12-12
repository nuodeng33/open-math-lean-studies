import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots

namespace MF25.APolarCubic

open Polynomial Set

noncomputable def Q (x : ℝ) : ℝ := 64*x^3 - 24*x^2 - 4*x + 1

noncomputable def lo : Fin 3 → ℝ
  | 0 => -1
  | 1 => 1/8
  | 2 => 1/4

noncomputable def hi : Fin 3 → ℝ
  | 0 => 0
  | 1 => 1/4
  | 2 => 1

theorem root_in_each (i : Fin 3) : ∃ x ∈ Ioo (lo i) (hi i), Q x = 0 := by
  have hc : Continuous Q := by unfold Q; fun_prop
  fin_cases i
  · exact intermediate_value_Ioo (a := (-1 : ℝ)) (b := 0) (by norm_num)
      hc.continuousOn ⟨by norm_num [Q], by norm_num [Q]⟩
  · exact intermediate_value_Ioo' (a := (1/8 : ℝ)) (b := 1/4) (by norm_num)
      hc.continuousOn ⟨by norm_num [Q], by norm_num [Q]⟩
  · exact intermediate_value_Ioo (a := (1/4 : ℝ)) (b := 1) (by norm_num)
      hc.continuousOn ⟨by norm_num [Q], by norm_num [Q]⟩

noncomputable def P : ℝ[X] := C 64*X^3 - C 24*X^2 - C 4*X + 1

theorem degree_three : P.natDegree = 3 := by
  unfold P
  compute_degree!

theorem eval_P (x : ℝ) : P.eval x = Q x := by simp [P, Q]

/-- The three open intervals isolate all real roots, in increasing order. -/
theorem exactly_three :
    ∃ r : Fin 3 → ℝ, StrictMono r ∧ (∀ i, r i ∈ Ioo (lo i) (hi i)) ∧
      ∀ x : ℝ, Q x = 0 ↔ ∃ i, r i = x := by
  classical
  choose r hr using root_in_each
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hsep : hi i.castSucc ≤ lo i.succ := by
      fin_cases i
      · exact (by norm_num : (0 : ℝ) ≤ 1/8)
      · exact le_rfl
    exact ((hr i.castSucc).1.2.trans_le hsep).trans (hr i.succ).1.1
  refine ⟨r, hm, fun i => (hr i).1, ?_⟩
  have hp : P ≠ 0 := by
    intro hz
    have h := degree_three
    simp [hz] at h
  have hall : Finset.univ.image r = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_P]
      exact (hr i).2
    · rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans degree_three.le)
  intro x
  rw [← eval_P, ← IsRoot.def, ← mem_roots hp, ← Multiset.mem_toFinset, ← hall]
  simp

theorem root_location (x : ℝ) (hx : Q x = 0) :
    (x < 0 ∨ 1/8 < x) ∧ x ≠ 1/4 := by
  obtain ⟨r, _, hloc, hall⟩ := exactly_three
  obtain ⟨i, hi'⟩ := (hall x).mp hx
  have h := hloc i
  rw [hi'] at h
  fin_cases i <;> norm_num [lo, hi, Set.mem_Ioo] at h
  · exact ⟨Or.inl h.2, by linarith⟩
  · exact ⟨Or.inr h.1, h.2.ne⟩
  · exact ⟨Or.inr (by linarith), h.1.ne'⟩

theorem root_positivity (x : ℝ) (hx : Q x = 0) :
    0 < x/(8*x-1) ∧ 0 < (4*x-1)^2*(64*x^2-8*x+1)*x/(8*x-1) := by
  obtain ⟨hl, hn⟩ := root_location x hx
  have hp : 0 < x/(8*x-1) := by
    rcases hl with h | h
    · exact div_pos_of_neg_of_neg h (by linarith)
    · exact div_pos (by linarith) (by linarith)
  have hs : 0 < (4*x-1)^2 := sq_pos_of_ne_zero (by intro h; apply hn; linarith)
  have hq : 0 < 64*x^2-8*x+1 := by nlinarith [sq_nonneg (8*x-1/2)]
  exact ⟨hp, by rw [mul_div_assoc]; exact mul_pos (mul_pos hs hq) hp⟩

theorem ratio_identity (g x i : ℝ) (hg : g ≠ 0) (hx : x ≠ 1/8) (hy : x ≠ 1/4)
    (hi : i = (1-4*x)*g/(2*(8*x-1))) :
    -(i/16 - g*x*(x-1/4))/(2*i) = -(64*x^2-8*x+1)/32 := by
  have h8 : 8*x-1 ≠ 0 := by intro h; apply hx; linarith
  have h4 : 1-4*x ≠ 0 := by intro h; apply hy; linarith
  have hden := mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) h8
  have hin : i ≠ 0 := by rw [hi]; exact div_ne_zero (mul_ne_zero h4 hg) hden
  rw [eq_div_iff hden] at hi
  rw [div_eq_iff (mul_ne_zero (by norm_num : (2 : ℝ) ≠ 0) hin)]
  linear_combination x * hi / 4

#print axioms root_in_each
#print axioms degree_three
#print axioms eval_P
#print axioms exactly_three
#print axioms root_location
#print axioms root_positivity
#print axioms ratio_identity

end MF25.APolarCubic
