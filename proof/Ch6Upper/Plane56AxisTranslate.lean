module
public import Ch6Upper.Plane56AxisScale
public import Mathlib.Data.Nat.Choose.Bounds

@[expose] public section

/-! Both error estimates use the same centering operator. Coefficients
below the observed index do not enter the translated row. -/
namespace Ch6Upper.Plane56.Axis
open Polynomial StructureCompetition.IsolatedGaps
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 24000

def shiftCost : ℝ := 57 * 2^56

theorem shiftCost_pos : 0 < shiftCost := by unfold shiftCost; positivity

theorem taylor_rows {p : ℝ[X]} (dp : p.natDegree ≤ 56) (a : ℝ) (j : ℕ) :
    (taylor a p).coeff j =
    ∑ i : Fin 57, p.coeff i.val * (a^(i.val-j) * (i.val.choose j : ℝ)) := by
  have eq : make (fun i : Fin 57 => p.coeff i.val) = p := make_inv (by omega)
  conv_lhs => rw [← eq]
  simp only [taylor_apply,make,sum_comp,mul_comp,C_comp,pow_comp,X_comp,
    finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]

theorem taylor_heads {p : ℝ[X]} (dp : p.natDegree ≤ 56) (a : ℝ) :
    (taylor a p).coeff 56 = p.coeff 56 ∧
    (taylor a p).coeff 55 = p.coeff 55 + 56 * a * p.coeff 56 := by
  constructor
  · rw [taylor_rows dp, Finset.sum_eq_single (56:Fin 57)]
    · norm_num
    · intro i _ hi
      rw [Nat.choose_eq_zero_of_lt (by omega : i.val < 56),Nat.cast_zero,mul_zero,mul_zero]
    · simp
  · rw [taylor_rows dp]
    let f (i : Fin 57) := p.coeff i.val * (a^(i.val-55) * (i.val.choose 55 : ℝ))
    have eq : ∑ i ∈ ({55,56} : Finset (Fin 57)), f i = ∑ i, f i := by
      apply Finset.sum_subset (Finset.subset_univ _)
      intro i _ hi
      simp only [Finset.mem_insert,Finset.mem_singleton] at hi
      unfold f
      rw [Nat.choose_eq_zero_of_lt (by omega : i.val < 55),Nat.cast_zero,mul_zero,mul_zero]
    rw [←eq,Finset.sum_pair (by decide : (55:Fin 57) ≠ 56)]
    norm_num [f]
    ring

theorem binomial_cap (i : Fin 57) (j : ℕ) : (i.val.choose j : ℝ) ≤ 2^56 := by
  exact_mod_cast (Nat.choose_le_two_pow i.val j).trans
    (Nat.pow_le_pow_right (by decide) (show i.val ≤ 56 by omega))

theorem translate_bound {p : ℝ[X]} (dp : p.natDegree ≤ 56) {a M : ℝ}
    (ha : |a| ≤ 1) (hM : 0 ≤ M) (j : ℕ)
    (hp : ∀ i : Fin 57, j ≤ i.val → |p.coeff i.val| ≤ M) :
    |(taylor a p).coeff j| ≤ shiftCost * M := by
  rw [taylor_rows dp]
  calc
    _ ≤ ∑ i : Fin 57, |p.coeff i.val * (a^(i.val-j) * (i.val.choose j : ℝ))| :=
      Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin 57, M * (1 * 2^56) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : j ≤ i.val
      · rw [abs_mul,abs_mul,abs_pow,abs_of_nonneg (show 0 ≤ (i.val.choose j : ℝ) by positivity)]
        apply mul_le_mul (hp i h) _ (by positivity) hM
        exact mul_le_mul (pow_le_one₀ (abs_nonneg a) ha) (binomial_cap i j) (by positivity) zero_le_one
      · rw [Nat.choose_eq_zero_of_lt (by omega : i.val < j),Nat.cast_zero,
             mul_zero,mul_zero,abs_zero]
        positivity
    _ = _ := by simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
                   Nat.cast_ofNat,shiftCost]; ring

theorem change_bound {p : ℝ[X]} (dp : p.natDegree ≤ 56) {a M : ℝ}
    (ha : |a| ≤ 1) (hM : 0 ≤ M)
    (hp : ∀ i : Fin 57, |p.coeff i.val| ≤ M) (j : ℕ) :
    |(taylor a p).coeff j - p.coeff j| ≤ shiftCost * M * |a| := by
  have h0 := taylor_rows dp 0 j
  rw [show taylor (0:ℝ) p = p by simp] at h0
  rw [taylor_rows dp]
  conv_lhs => arg 1; rhs; rw [h0]
  rw [← Finset.sum_sub_distrib]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  calc
    _ ≤ ∑ _ : Fin 57, M * (|a| * 2^56) := by
      apply Finset.sum_le_sum
      intro i _
      by_cases h : i.val ≤ j
      · rw [Nat.sub_eq_zero_of_le h,pow_zero,pow_zero,sub_self,abs_zero]
        positivity
      · have hd : i.val-j ≠ 0 := by omega
        rw [zero_pow hd,zero_mul,mul_zero,sub_zero,abs_mul,abs_mul,abs_pow,
            abs_of_nonneg (show 0 ≤ (i.val.choose j : ℝ) by positivity)]
        have he : |a|^(i.val-j) ≤ |a| := by
          rw [show i.val-j = (i.val-j-1)+1 by omega,pow_succ]
          exact mul_le_of_le_one_left (abs_nonneg _) (pow_le_one₀ (abs_nonneg _) ha)
        exact mul_le_mul (hp i) (mul_le_mul he (binomial_cap i j) (by positivity)
          (abs_nonneg _)) (by positivity) hM
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul,
        Nat.cast_ofNat,shiftCost]
      ring

#print axioms taylor_heads
#print axioms translate_bound
#print axioms change_bound
end
end Ch6Upper.Plane56.Axis
