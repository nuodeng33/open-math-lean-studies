module

public import AScalar.Operator

/-! MEAN-PAIR. An explicit correction bound in the Euclidean coefficient norm, with no denominator estimate. -/
@[expose] public section
namespace MultiplicationBudget.AScalar
open Polynomial ABCCommon MeanPair
noncomputable section

variable {H D M Q S f g w p q F G r : ℝ[X]} {a b c d e z μ κ α t : ℝ}
  {U V W Y : Space ℝ} {m n : ℕ}


lemma scalar_cap (hm : Centered 16 M) (hd : Centered 12 D) (hw : w.natDegree ≤ 12) (κ : ℝ) :
    (scalar M D w κ).natDegree ≤ 32 :=
  (natDegree_add_le ..).trans (max_le ((natDegree_sub_le ..).trans
    (max_le hm.toTop.square.cap ((natDegree_C_mul_le ..).trans
      (hd.toTop.square.cap.trans (by decide))))) (hw.trans (by decide)))

lemma Candidate.low (z : Candidate) : z.readout.natDegree ≤ 12 := by
  have hh : Centered 8 (prefixH z.mean z.diff) := stem_center _ _ _
  have hv : Cap (supplied z.mean z.diff) 12 := (oct_cap hh).add z.hd.cap
  exact hv _ z.hw

lemma clean_norm (M D : ℝ[X]) :
    ‖coeffs 16 (clean M D)‖ ≤ ‖coeffs 16 M‖ + |resR M D| := by
  rw [clean,correct,coeffs_sub,←norm_term (show 11 ≤ 16 by decide) (resR M D)]
  exact norm_sub_le ..

lemma shifted_norm (h : p.natDegree ≤ 16) : ‖coeffs 32 (p*X^11)‖ = ‖coeffs 16 p‖ :=
  (norm_shift p 11 21).trans (norm_enlarge h (by decide))

theorem correction_bound (hm : Centered 16 M) (D w : ℝ[X]) (κ : ℝ) :
    ‖coeffs 32 (scalar M D w κ - scalar (clean M D) D w κ)‖ ≤
      |resR M D| *(2*‖coeffs 16 M‖+|resR M D|) := by
  have hn := (natDegree_add_le ..).trans (max_le hm.cap (clean_top hm D).cap)
  rw [show scalar M D w κ - scalar (clean M D) D w κ =
        resR M D • ((M+clean M D)*X^11) by
      rw [scalar,scalar,clean,correct,smul_eq_C_mul];ring,
    coeffs_smul,norm_smul,Real.norm_eq_abs,shifted_norm hn,coeffs_add]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (norm_add_le ..).trans ?_
  linarith only [clean_norm M D]

def Candidate.penalty (z : Candidate) :=
  ‖transform z.scale z.shift‖ * |z.R| * (2*‖coeffs 16 z.mean‖ + |z.R|)

theorem Candidate.bound (z : Candidate) :
    dist (coeffs 32 z.image) (coeffs 32 z.realization) ≤ z.penalty := by
  refine (transform_sub _ _ (scalar_cap z.hm z.hd z.low z.weight)
    (scalar_cap (clean_top z.hm z.diff) z.hd z.low z.weight)).trans ?_
  rw [penalty,mul_assoc]
  exact mul_le_mul_of_nonneg_left (correction_bound z.hm _ _ _) (norm_nonneg _)

end
end MultiplicationBudget.AScalar
