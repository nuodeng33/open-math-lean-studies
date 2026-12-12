import Mathlib.Tactic
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Algebra.Polynomial.Roots

namespace MF25.ARayRealRoots

open Polynomial Set

noncomputable def f (x : ℝ) : ℝ := 14*x^4 + 140*x^3 + 140*x^2 + 28*x + 1

noncomputable def lo : Fin 4 → ℝ
  | 0 => -9
  | 1 => -9/10
  | 2 => -11/50
  | 3 => -1/20

noncomputable def hi : Fin 4 → ℝ
  | 0 => -8
  | 1 => -4/5
  | 2 => -1/5
  | 3 => -1/25

theorem root_in_each (i : Fin 4) : ∃ x ∈ Ioo (lo i) (hi i), f x = 0 := by
  have hc : Continuous f := by unfold f; fun_prop
  fin_cases i
  · exact intermediate_value_Ioo' (a := (-9 : ℝ)) (b := -8) (by norm_num)
      hc.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  · exact intermediate_value_Ioo (a := (-9/10 : ℝ)) (b := -4/5) (by norm_num)
      hc.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  · exact intermediate_value_Ioo' (a := (-11/50 : ℝ)) (b := -1/5) (by norm_num)
      hc.continuousOn ⟨by norm_num [f], by norm_num [f]⟩
  · exact intermediate_value_Ioo (a := (-1/20 : ℝ)) (b := -1/25) (by norm_num)
      hc.continuousOn ⟨by norm_num [f], by norm_num [f]⟩

noncomputable def P : ℝ[X] := C 14*X^4 + C 140*X^3 + C 140*X^2 + C 28*X + 1

theorem degree_four : P.natDegree = 4 := by
  unfold P
  compute_degree!

theorem eval_P (x : ℝ) : P.eval x = f x := by simp [P, f]

/-- The four open intervals isolate all real roots, in increasing order. -/
theorem exactly_four :
    ∃ r : Fin 4 → ℝ, StrictMono r ∧ (∀ i, r i ∈ Ioo (lo i) (hi i)) ∧
      ∀ x : ℝ, f x = 0 ↔ ∃ i, r i = x := by
  classical
  choose r hr using root_in_each
  have hm : StrictMono r := by
    apply Fin.strictMono_iff_lt_succ.mpr
    intro i
    have hsep : hi i.castSucc ≤ lo i.succ := by
      fin_cases i
      · exact (by norm_num : (-8 : ℝ) ≤ -9/10)
      · exact (by norm_num : (-4/5 : ℝ) ≤ -11/50)
      · exact (by norm_num : (-1/5 : ℝ) ≤ -1/20)
    exact ((hr i.castSucc).1.2.trans_le hsep).trans (hr i.succ).1.1
  refine ⟨r, hm, fun i => (hr i).1, ?_⟩
  have hp : P ≠ 0 := by
    intro hz
    have h := degree_four
    simp [hz] at h
  have hall : Finset.univ.image r = P.roots.toFinset := by
    apply Finset.eq_of_subset_of_card_le
    · intro x hx
      obtain ⟨i, _, rfl⟩ := Finset.mem_image.mp hx
      rw [Multiset.mem_toFinset, mem_roots hp, IsRoot.def, eval_P]
      exact (hr i).2
    · rw [Finset.card_image_of_injective _ hm.injective, Finset.card_univ, Fintype.card_fin]
      exact (Multiset.toFinset_card_le _).trans ((card_roots' P).trans degree_four.le)
  intro x
  rw [← eval_P, ← IsRoot.def, ← mem_roots hp, ← Multiset.mem_toFinset, ← hall]
  simp

#print axioms root_in_each
#print axioms degree_four
#print axioms eval_P
#print axioms exactly_four

end MF25.ARayRealRoots
