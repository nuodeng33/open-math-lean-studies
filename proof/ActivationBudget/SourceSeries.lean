module

public import ActivationBudget.WeightedRate
public import Mathlib.Algebra.Field.GeomSum

@[expose] public section
namespace MultiplicationBudget.ActivationBudget
open Finset WeightedActivation
set_option exponentiation.threshold 512
noncomputable section

/-- Summing the individual Jensen bound; each source's bucket counts are
bounded by the actual source mass. -/
theorem thick_sum (I H : Finset ℕ) (L P B r : ℕ → ℝ)
    (m : ℕ → ℕ → ℝ) (K : ℝ) (hK : 0 < K)
    (hL : ∀ i ∈ I, 2 ≤ L i) (hP : ∀ i ∈ I, P i ≤ 2*L i*K)
    (hB : ∀ k ∈ H, K/200 ≤ B k)
    (hm : ∀ i ∈ I, ∀ k ∈ H, 0 ≤ m i k)
    (hMass : ∀ i ∈ I, ∑ k ∈ H, m i k ≤ P i)
    (hoff : ∀ k ∈ H, off r k ≤ ∑ i ∈ I, (m i k/B k)*(L i)^(-300:ℝ)) :
    ∑ k ∈ H, off r k ≤ 400*(∑ i ∈ I, (L i)^(-299:ℝ)) := by
  calc
    _ ≤ ∑ k ∈ H, ∑ i ∈ I, (200/K)*(m i k*(L i)^(-300:ℝ)) := by
      apply sum_le_sum
      intro k hk
      refine (hoff k hk).trans (sum_le_sum fun i hi => ?_)
      have hp : 0 < B k := by linarith [hB k hk]
      have hcoef : 1/B k ≤ 200/K := by
        apply (div_le_div_iff₀ hp hK).mpr
        linarith [hB k hk]
      have hn : 0 ≤ m i k*(L i)^(-300:ℝ) := by
        exact mul_nonneg (hm i hi k hk) (Real.rpow_nonneg (by linarith [hL i hi]) _)
      calc
        _ = (1/B k)*(m i k*(L i)^(-300:ℝ)) := by ring
        _ ≤ _ := mul_le_mul_of_nonneg_right hcoef hn
    _ = ∑ i ∈ I, ∑ k ∈ H, (200/K)*(m i k*(L i)^(-300:ℝ)) := sum_comm
    _ = ∑ i ∈ I, (200/K)*((∑ k ∈ H, m i k)*(L i)^(-300:ℝ)) := by
      apply sum_congr rfl
      intro i hi
      rw [sum_mul,mul_sum]
    _ ≤ ∑ i ∈ I, (200/K)* (P i*(L i)^(-300:ℝ)) := by
      exact sum_le_sum fun i hi => mul_le_mul_of_nonneg_left
        (mul_le_mul_of_nonneg_right (hMass i hi) (Real.rpow_nonneg (by linarith [hL i hi]) _))
        (by positivity)
    _ ≤ ∑ i ∈ I, 400*(L i)^(-299:ℝ) := by
      apply sum_le_sum
      intro i hi
      have hLi : 0 < L i := by linarith [hL i hi]
      calc
        _ ≤ (200/K)*((2*L i*K)*(L i)^(-300:ℝ)) :=
          mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (hP i hi)
            (Real.rpow_nonneg hLi.le _)) (by positivity)
        _ = _ := by
          have hpow : (L i)^ (1:ℝ)*(L i)^(-300:ℝ) = (L i)^(-299:ℝ) := by
            rw [← Real.rpow_add hLi]
            norm_num
          rw [Real.rpow_one] at hpow
          rw [← hpow]
          field_simp
          ring
    _ = _ := by rw [mul_sum]

/-- The reverse source enumeration starts at the smallest source; this is
the same source sequence read backwards, not a different size assumption. -/
lemma source_lower (L : ℕ → ℝ) (g : ℕ) (hbase : 2 ≤ L 0)
    (hstep : ∀ j, j+1 < g → (3/2:ℝ)*L j ≤ L (j+1)) :
    ∀ j, j < g → 2*(3/2:ℝ)^j ≤ L j := by
  intro j
  induction j with
  | zero => simpa using fun _ : 0 < g => hbase
  | succ j ih =>
    intro hj
    have h := ih (by omega)
    have hmul := mul_le_mul_of_nonneg_left h (by norm_num : (0:ℝ) ≤ 3/2)
    rw [pow_succ]
    linarith [hstep j hj]

lemma source_term (L : ℕ → ℝ) (g : ℕ) (hbase : 2 ≤ L 0)
    (hstep : ∀ j, j+1 < g → (3/2:ℝ)*L j ≤ L (j+1))
    (j : ℕ) (hj : j < g) :
    (L j)^(-299:ℝ) ≤ (2:ℝ)^(-299:ℝ)*(((2/3:ℝ)^299)^j) := by
  have hlo := source_lower L g hbase hstep j hj
  have hpos : 0 < 2*(3/2:ℝ)^j := by positivity
  have hpow := Real.rpow_le_rpow hpos.le hlo (by norm_num : (0:ℝ) ≤ 299)
  have hLp : 0 < L j := hpos.trans_le hlo
  have hinv := inv_anti₀ (Real.rpow_pos_of_pos hpos 299) hpow
  rw [← Real.rpow_neg hLp.le,← Real.rpow_neg hpos.le] at hinv
  refine hinv.trans_eq ?_
  rw [Real.mul_rpow (by norm_num : (0:ℝ) ≤ 2) (by positivity)]
  congr 1
  rw [← Real.rpow_natCast,← Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2),mul_comm,
    Real.rpow_mul (by norm_num : (0:ℝ) ≤ 3/2),Real.rpow_natCast,
    Real.rpow_neg (by norm_num : (0:ℝ) ≤ 3/2),← Real.rpow_natCast,
    ← Real.inv_rpow (by norm_num : (0:ℝ) ≤ 3/2)]
  norm_num

theorem source_series (L : ℕ → ℝ) (g : ℕ) (hbase : 2 ≤ L 0)
    (hstep : ∀ j, j+1 < g → (3/2:ℝ)*L j ≤ L (j+1)) :
    ∑ j ∈ range g, (L j)^(-299:ℝ) ≤ (2:ℝ)^(-299:ℝ)/(1-(2/3:ℝ)^299) := by
  let q : ℝ := (2/3:ℝ)^299
  have hq₀ : 0 ≤ q := by positivity
  have hq₁ : q < 1 := by dsimp [q]; exact pow_lt_one₀ (by norm_num) (by norm_num) (by decide)
  calc
    _ ≤ ∑ j ∈ range g, (2:ℝ)^(-299:ℝ)*q^j :=
      sum_le_sum fun j hj => source_term L g hbase hstep j (mem_range.mp hj)
    _ = (2:ℝ)^(-299:ℝ)*((1-q^g)/(1-q)) := by
      rw [← mul_sum,geom_sum_eq hq₁.ne]
      have h : q-1 ≠ 0 := sub_ne_zero.mpr hq₁.ne
      have h' : 1-q ≠ 0 := sub_ne_zero.mpr hq₁.ne'
      field_simp
      ring
    _ ≤ _ := by
      change (2:ℝ)^(-299:ℝ)*((1-q^g)/(1-q)) ≤ (2:ℝ)^(-299:ℝ)/(1-q)
      calc
        _ ≤ (2:ℝ)^(-299:ℝ)*(1/(1-q)) := mul_le_mul_of_nonneg_left
          (div_le_div_of_nonneg_right (sub_le_self 1 (pow_nonneg hq₀ g)) (sub_nonneg.mpr hq₁.le))
          (by positivity)
        _ = _ := by ring

theorem thick_exponent (H : Finset ℕ) (r : ℕ → ℝ)
    (h : ∑ k ∈ H, off r k ≤ 400*((2:ℝ)^(-299:ℝ)/(1-(2/3:ℝ)^299))) :
    Real.exp ((2:ℝ)^19*(∑ k ∈ H, off r k)) < 2 := by
  have hq : (2/3:ℝ)^299 ≤ 2/3 := by
    have h := pow_le_pow_of_le_one (by norm_num : (0:ℝ) ≤ 2/3)
      (by norm_num : (2/3:ℝ) ≤ 1) (by decide : (1:ℕ) ≤ 299)
    simpa using h
  have hpos : 0 < 1-(2/3:ℝ)^299 := by linarith
  have hbound : (2:ℝ)^(-299:ℝ)/(1-(2/3:ℝ)^299) ≤ 3*(2:ℝ)^(-299:ℝ) := by
    apply (div_le_iff₀ hpos).mpr
    nlinarith [mul_nonneg (by positivity : 0 ≤ (2:ℝ)^(-299:ℝ))
      (show 0 ≤ 3*(1-(2/3:ℝ)^299)-1 by linarith)]
  have he : (2:ℝ)^19*(∑ k ∈ H, off r k) ≤ (2:ℝ)^19*(400*(3*(2:ℝ)^(-299:ℝ))) :=
    mul_le_mul_of_nonneg_left (h.trans (mul_le_mul_of_nonneg_left hbound (by norm_num))) (by positivity)
  have hn : (2:ℝ)^19*(400*(3*(2:ℝ)^(-299:ℝ))) < 1/2 := by
    rw [Real.rpow_neg (by norm_num : (0:ℝ) ≤ 2)]
    norm_num
  calc
    _ < Real.exp (Real.log 2) := Real.exp_lt_exp.mpr (he.trans_lt (hn.trans_le log_two_bounds.1))
    _ = 2 := Real.exp_log (by norm_num)

end
end MultiplicationBudget.ActivationBudget
