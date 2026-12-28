module

public import LogRank.SquareAdvMeasure

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {Z : Type} [Fintype Z] {d : ℕ}

/-- For a fixed output pair, the first letter of the input can be taken
from the first word at total cost at most the weight of the first slot. -/
theorem first_weight (u v : List Z) (a b : ℝ) (ha : 0 ≤ a)
    (h : ∀ x y : List Z, (∑ w : Key Z d, splitSum w.val (hits x y)) *
        (a^x.length * b^y.length) ≤ 1) :
    (∑ z : Z, ∑ w : Key Z d, splitSum w.val (fun p q => hits u v (z :: p) q)) *
        (a^u.length * b^v.length) ≤ a := by
  classical
  cases u with
  | nil => simpa only [head_left_nil,sum_const_zero,zero_mul] using ha
  | cons x u =>
    rw [sum_comm]
    simp only [head_left_cons,sum_ite_eq',mem_univ,ite_true,List.length_cons,pow_succ]
    rw [mul_right_comm (a ^ u.length) a (b ^ v.length),← mul_assoc]
    exact mul_le_of_le_one_left ha (h u v)

theorem split_weight (d : ℕ) (u v : List Z) (a b : ℝ) (ha : 0 ≤ a)
    (hb : 0 ≤ b) (hab : a+b=1) :
    (∑ w : Key Z d, splitSum w.val (hits u v)) * (a^u.length * b^v.length) ≤ 1 := by
  induction d generalizing u v a b with
  | zero =>
    rw [key_sum_zero]
    change hits u v [] [] * _ ≤ 1
    by_cases he : [] = u ∧ [] = v
    · obtain ⟨rfl,rfl⟩ := he
      simp [hits]
    rw [hits,ite_eq_right he,zero_mul]
    exact zero_le_one
  | succ d ih =>
    rw [key_sum_succ]
    change (hits u v [] [] +
      ∑ z : Z, ∑ w : Key Z d, splitSum (z :: w.val) (hits u v)) * _ ≤ 1
    by_cases h : [] = u ∧ [] = v
    · obtain ⟨rfl,rfl⟩ := h
      have he : hits ([] : List Z) [] [] [] = 1 := ite_eq_left ⟨rfl,rfl⟩
      simp only [splitSum,head_flip,head_left_nil,he,sum_const_zero,add_zero,
        List.length_nil,pow_zero,mul_one,le_refl]
    rw [show hits u v [] [] = 0 from ite_eq_right h,zero_add]
    simp only [splitSum,head_flip,sum_add_distrib]
    rw [add_mul]
    have h1 := first_weight u v a b ha (fun x y => ih x y a b ha hb hab)
    have h2 := first_weight v u b a hb (fun x y => ih x y b a hb ha ((add_comm _ _).trans hab))
    rw [mul_comm (b^v.length)] at h2
    exact (add_le_add h1 h2).trans_eq hab

def weightedCut (Z : Type) (d : ℕ) (a b : ℝ) : Matrix (Duo Z d) (Key Z d) ℝ :=
  Matrix.of fun p w => cut Z d p w * (a^p.1.val.length * b^p.2.val.length)

omit [Fintype Z] in
theorem constant_word (a : ℝ) (w : Key Z d) :
    Jet.eval (fun _ : Z => a) w = a^w.val.length := by
  change (w.val.map (Function.const Z a)).prod = _
  rw [List.map_const,List.prod_replicate]

theorem weightedCut_col (a b : ℝ) (hab : a+b=1) (w : Key Z d) :
    (∑ p, weightedCut Z d a b p w) = 1 := by
  have he := congrFun (cut_eval (fun _ : Z => a) (fun _ => b)) w
  change (∑ p, cut Z d p w * (Jet.eval (fun _ => a) p.1 * Jet.eval (fun _ => b) p.2))
    = Jet.eval (fun _ => a+b) w at he
  simpa only [weightedCut,of_apply,constant_word,hab,one_pow] using he

theorem weightedCut_cost (Z : Type) [Fintype Z] (d : ℕ) (a b : ℝ)
    (ha : 0 ≤ a) (hb : 0 ≤ b) (hab : a+b=1) :
    Cost (weightedCut Z d a b) 1 := by
  have hn (p) (w) : 0 ≤ weightedCut Z d a b p w :=
    mul_nonneg (cut_nonneg p w) (by positivity)
  have hr (p) : ∑ w, weightedCut Z d a b p w ≤ 1 := by
    simp only [weightedCut,of_apply,← sum_mul]
    exact split_weight d p.1.val p.2.val a b ha hb hab
  intro x
  simpa only [one_mul,en,Moment.test] using schur_test hn hr
    (fun w => (weightedCut_col a b hab w).le) zero_le_one x

end LogRank.Square
