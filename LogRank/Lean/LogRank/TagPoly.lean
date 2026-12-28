module

public import LogRank.TagPolyFactors

/-! A small one-variable adjustment that takes two prescribed values on distinct nonzero nodes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset Polynomial
open scoped Classical

private theorem tag_ratios {k : ℕ} (hk : 2 ≤ k) {t : ℝ} (ht : t ≠ 0) :
    ∃ r : Fin k → ℝ, Function.Injective r ∧ (∀ i, r i ≠ 0) ∧
      (∀ i, r i ≠ 1) ∧ ∏ i, r i = t := by
  obtain ⟨n,rfl⟩ := Nat.exists_eq_succ_of_ne_zero (show k ≠ 0 by omega)
  have hn : 1 ≤ n := by omega
  let v (i : Fin n) := 2 + |t| + (i.val : ℝ)
  have hv (i : Fin n) : 1 < v i := by
    unfold v
    linarith only [abs_nonneg t,Nat.cast_nonneg (α := ℝ) i.val]
  have hi : Function.Injective v := by
    intro i j he
    exact Fin.ext (Nat.cast_injective (R := ℝ) (add_left_cancel he))
  let P := ∏ i, v i
  have hprod (S : Finset (Fin n)) : 1 ≤ ∏ i ∈ S, v i := by
    induction S using Finset.induction_on with
    | empty => simp
    | @insert i S hi ih =>
      rw [prod_insert hi]
      exact one_le_mul_of_one_le_of_one_le (hv i).le ih
  have hp : 1 ≤ P := hprod univ
  have h₀ := zero_lt_one.trans_le hp
  have hm : t < P := by
    let i : Fin n := ⟨0,hn⟩
    have hle : v i ≤ P := by
      unfold P
      rw [← mul_prod_erase univ v (mem_univ i)]
      exact le_mul_of_one_le_right (zero_le_one.trans (hv _).le)
        (hprod _)
    refine lt_of_lt_of_le ?_ hle
    unfold v
    linarith only [le_abs_self t,Nat.cast_nonneg (α := ℝ) i.val]
  have hz : t / P < 1 := (div_lt_one h₀).mpr hm
  refine ⟨Fin.cons (t/P) v,Fin.cons_injective_iff.mpr ⟨?_,hi⟩,?_,?_,?_⟩
  · rintro ⟨i,he⟩
    exact (hv i).not_ge (he.trans_le hz.le)
  · intro i
    cases i using Fin.cases with
    | zero => exact div_ne_zero ht h₀.ne'
    | succ j => exact (zero_lt_one.trans (hv j)).ne'
  · intro i
    cases i using Fin.cases with
    | zero => exact hz.ne
    | succ j => exact (hv j).ne'
  rw [Fin.prod_univ_succ,Fin.cons_zero]
  simp only [Fin.cons_succ]
  exact div_mul_cancel₀ t h₀.ne'

theorem tag_poly {k : ℕ} (hk : 2 ≤ k) {θ : ℝ} (hθ : 0 < θ) (c : ℝ) :
    ∃ (w : Fin (k+1) → ℝ) (p : Polynomial ℝ), Function.Injective w ∧
      (∀ i, w i ≠ 0) ∧ p.natDegree ≤ k ∧ p.eval 0 = 0 ∧
      ∀ i, c + p.eval (w i) ∈ ({0,θ} : Set ℝ) := by
  by_cases hc : c = 0
  · refine ⟨fun i => (i.val:ℝ)+1,0,?_,fun i => ?_,by simp,by simp,fun i => ?_⟩
    · intro i j h
      exact Fin.ext (Nat.cast_injective (R := ℝ) (add_right_cancel h))
    · positivity
    simp [hc]
  obtain ⟨r,hi,hr,hne,ht⟩ := tag_ratios hk (div_ne_zero hθ.ne' hc)
  let w (i : Fin k) := (1-r i)⁻¹
  have hw : Function.Injective w := by
    intro i j h
    exact hi (sub_right_injective (inv_inj.mp h))
  have hz (i : Fin k) : w i ≠ 0 := inv_ne_zero (sub_ne_zero.mpr (hne i).symm)
  have ho : 1 ∉ Set.range w := by
    rintro ⟨i,h⟩
    exact hr i (by linarith only [show 1-r i = 1 from inv_eq_one.mp h])
  refine ⟨Fin.cons 1 w,C c * tagFactors w - C c,Fin.cons_injective_iff.mpr ⟨ho,hw⟩,
    ?_,?_,?_,?_⟩
  · intro i
    cases i using Fin.cases with
    | zero => exact one_ne_zero
    | succ j => exact hz j
  · exact (natDegree_sub_le _ _).trans
      (max_le ((natDegree_C_mul_le _ _).trans (tagFactors_degree w)) (by simp))
  · rw [eval_sub,eval_mul,eval_C,tagFactors_zero,mul_one,sub_self]
  intro i
  rw [eval_sub,eval_mul,eval_C,add_sub_cancel]
  cases i using Fin.cases with
  | zero =>
    rw [Fin.cons_zero,tagFactors_eval]
    simp only [w,inv_inv,mul_one,sub_sub_cancel,ht,mul_div_cancel₀ _ hc]
    simp
  | succ j => simp [tagFactors_root hz]

end LogRank.NilTest
