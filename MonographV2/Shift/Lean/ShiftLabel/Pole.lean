import ShiftLabel.Obstruction
import ShiftLabel.PoleHead
import Mathlib.Algebra.CharP.Algebra

namespace MultiplicationBudget.Ch3Shift
open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
noncomputable section
set_option maxHeartbeats 1200000
variable {ι E : Type*} [Field E] [Algebra ℚ E]

theorem determinant_map (e : Label ↪ ι) (ψ : MvPolynomial ι ℚ →ₐ[ℚ] E)
    (x : ℕ → E) (h : ∀ i : Label, ψ (MvPolynomial.X (e i)) = x i.val) :
    ψ (det (cv (labelFamily e))) = det (cv x) := by
  have eq : ψ ∘ cv (labelFamily e) = cv x := by
    rw [cv_map]
    apply cv_labels
    intro i hi
    rw [Function.comp_apply,labelFamily,dite_eq_left hi]
    exact h ⟨i,hi⟩
  rw [← eq]
  simp only [det,map_sub,map_mul,Function.comp_apply]

theorem determinant_ne (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (e : Label ↪ ι) (x : ℕ → E) (hxy : ∀ i : Label, y (e i) = x i.val) :
    det (cv x) ≠ 0 := by
  have h : ∀ i : Label, MvPolynomial.aeval y (MvPolynomial.X (e i) : MvPolynomial ι ℚ) = x i.val := by
    intro i
    rw [MvPolynomial.aeval_X,hxy]
  rw [← determinant_map e (MvPolynomial.aeval y) x h]
  intro hz
  have k := (algebraicIndependent_iff_injective_aeval.mp hy)
    (hz.trans (map_zero (MvPolynomial.aeval y)).symm)
  have hs : ∀ i : Label, specializeAt e (MvPolynomial.X (e i)) = specialization i.val := by
    intro i
    rw [specializeAt,MvPolynomial.aeval_X,e.injective.extend_apply]
  have d := determinant_map e (specializeAt e) specialization hs
  rw [k,map_zero,det,value0,value1,value4,value5] at d
  norm_num at d

theorem pole_rows_excluded (y : ι → E) (hy : AlgebraicIndependent ℚ y)
    (e : Label ↪ ι) (x : ℕ → E) (hxy : ∀ i : Label, y (e i) = x i.val) :
    ¬ PoleRows x := by
  intro h
  let : CharZero E := charZero_of_injective_algebraMap (algebraMap ℚ E).injective
  have hz := determinant_ne y hy e x hxy
  have z0 := h.h0
  rw [initial0] at z0
  have z6 := h.h6
  rw [initial6,evalR_merge,evalR_neg,z0,evalR,evalR,monomial1] at z6
  simp only [map_neg,map_ofNat,neg_zero,add_zero] at z6
  have hb := (mul_eq_zero.mp z6).resolve_left (by norm_num)
  have z8 := h.h8
  rw [initial8,evalR,evalR,evalR,evalMKey_zero,monomial2] at z8
  simp only [map_neg,map_one,map_ofNat,mul_one,add_zero] at z8
  have hf : x 2 = -3 := by linear_combination -z8
  have z10 := h.h10
  rw [initial10,evalR_merge,evalR,evalR,evalR,evalMKey_zero,monomial2,hf] at z10
  simp only [map_ofNat,mul_one,add_zero] at z10
  have he : evalR 41 x pairAL = 0 := by linear_combination z10
  have hp := he
  rw [pairAL_eval] at hp
  rw [grouped0] at z0
  have ha : x 0 = 0 := by
    apply (mul_eq_zero.mp (show det (cv x) * x 0 = 0 from ?_)).resolve_left hz
    unfold det
    linear_combination cv x 4 * z0 - cv x 0 * hp
  have hl : x 8 = 0 := by
    apply (mul_eq_zero.mp (show det (cv x) * x 8 = 0 from ?_)).resolve_left hz
    unfold det
    linear_combination cv x 1 * hp - cv x 5 * z0
  have z9 := h.h9
  rw [initial9,evalR_merge,evalR_scale,he,mul_zero,add_zero,
    evalR,evalR,evalR,evalR,evalMKey_zero,monomial2,monomial3] at z9
  simp only [map_ofNat,map_neg,map_one] at z9
  have hg : x 3 = 16*x 2+8 := by linear_combination -z9
  have z7 := h.h7
  rw [initial7_eval x ha hb hl] at z7
  exact incompatible_tail _ _ hf hg (sub_eq_zero.mp z7).symm

#print axioms determinant_ne
#print axioms pole_rows_excluded
end
end MultiplicationBudget.Ch3Shift
