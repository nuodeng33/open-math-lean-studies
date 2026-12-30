module

public import LogRank.BrookSourceRates
public import LogRank.BrookAct

/-! Complex extension of the separated estimate at every quadrature node. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Real Matrix Jet Compression
open scoped Classical
variable {I J H : Type} [Fintype I] [Fintype J] [Fintype H] {d k m n : ℕ}

namespace SourceProof
variable {M : Matrix I (I × I) ℝ} {a : ℝ}

theorem couple_apply (M : Matrix I (I × I) ℝ) (X Y : I → FieldOf I)
    (g : I → ℂ) :
    (fun o => couple M X Y o g) = applyC M (ct (fun i => X i g) (fun i => Y i g)) := by
  funext o
  simp only [couple, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, Pi.mul_apply,
    applyC, ct, Fintype.sum_prod_type]

theorem couple_pairs (hm : PairCost M a) (d : ℕ) (X Y : I → FieldOf I) :
    vsq d (couple M X Y) ≤
      2*a * vsq d (fun z : I × I => X z.1 * Y z.2) := by
  rw [vsq_ce, vsq_ce, mul_sum]
  refine sum_le_sum fun x _ => ?_
  rw [couple_apply, mul_left_comm (2*a)]
  exact mul_le_mul_of_nonneg_left (complex_pairs hm _ _) (prob_nn _)

variable [DecidableEq I]

theorem weighted_couple (M : Matrix I (I × I) ℝ) (f s : I → ℝ)
    (hs : ∀ i, s i ≠ 0) (X Y : I → FieldOf I) :
    couple (weighted M f s) (fun i => (↑((s i)⁻¹):ℂ) • X i) Y =
      fun o => (f o:ℂ) • couple M X Y o := by
  funext o
  simp only [couple, weighted_apply, smul_sum, smul_mul_assoc, smul_smul]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [← Complex.ofReal_mul, mul_assoc (_ * _) (s i), mul_inv_cancel₀ (hs i), mul_one,
    Complex.ofReal_mul]

end SourceProof

variable {Z : Type} [Fintype Z] {D : ℕ} {u : Coef Z D} {N : ℕ} {t : ℝ}

theorem couple_le (hu : central u) (ht : t ≤ bandTime (N+1))
    (d : ℕ) (X Y : Key Z D → FieldOf (Key Z D)) :
    vsq d (fun o =>
      (↑(W (bandTime (N+1)) (band u N o) t / √(b (band u N o) t)):ℂ) •
        couple (changeProduct (Q u)) X Y o) ≤
      (2:ℝ)^20 * vsq d (fun z : Key Z D × Key Z D =>
        ((↑((√(b (band u N z.1) t))⁻¹):ℂ) • X z.1) * Y z.2) := by
  have h := SourceProof.couple_pairs (rate_pairs hu ht) d
    (fun i => (↑((√(b (band u N i) t))⁻¹):ℂ) • X i) Y
  rw [SourceProof.weighted_couple _ _ _ (fun _ => (sqrt_pos.mpr (b_pos _ _)).ne'),
    show (2:ℝ) * 2^19 = 2^20 by norm_num] at h
  exact h

end LogRank.Square.Fast.Brook
