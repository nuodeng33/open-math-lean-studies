import KSFinalCentralizer
import Mathlib.LinearAlgebra.Matrix.Trace

namespace KSFinal
noncomputable section

variable {K A I : Type*} [Field K] [Ring A] [Algebra K A]

namespace Family
variable [DecidableEq I] [Fintype I]

variable (F : Family K I A)
variable (L : A →ₗ[K] K) (hL : ∀ x y, L (x*y) = L (y*x))
include hL


omit [Fintype I] [DecidableEq I] in
theorem trace_invariant (i : I) (x : A) : L (F.τ i x) = L x := by
  change L ((F.unit i).val * (x * ((F.unit i)⁻¹).val)) = L x
  rw [hL, mul_assoc,Units.inv_mul,mul_one]

variable [Invertible (2 : K)]

omit [Fintype I] [DecidableEq I] in
theorem trace_odd (i : I) (x : A) (h : F.τ i x = -x) : L x = 0 := by
  have ht := F.trace_invariant L hL i x
  rw [h,map_neg] at ht
  have hh : (2:K) • L x = 0 := by
    rw [two_smul]
    exact (congrArg (· + L x) ht.symm).trans (neg_add_cancel _)
  exact (smul_eq_zero.mp hh).resolve_left (Invertible.ne_zero _)

theorem trace_cross (hn : Fintype.card I % 2 = 0) {s t : Finset I} (hne : s ≠ t)
    (z : F.Z) : L (((F.word s)⁻¹).val * ((F.word t).val * z.val)) = 0 := by
  have hdiff : ¬ ∀ i, i ∈ label s ↔ i ∈ label t := by
    intro hst
    exact hne ((label_involutive hn).injective (Finset.ext hst))
  obtain ⟨i,hi⟩ := not_forall.mp hdiff
  apply F.trace_odd L hL i
  apply (F.word s).isUnit.mul_left_cancel
  have h := F.τ_mul i (F.word s).val (((F.word s)⁻¹).val * ((F.word t).val * z.val))
  rw [Units.mul_inv_cancel_left, F.word_sign, F.translate_sign] at h
  rw [mul_neg,Units.mul_inv_cancel_left]
  by_cases hs : i ∈ label s
  · have ht : i ∉ label t := fun ht => hi ⟨fun _ => ht,fun _ => hs⟩
    rw [ite_eq_left hs,ite_eq_right ht,neg_mul] at h
    exact (neg_eq_iff_eq_neg.mp h.symm)
  · have ht : i ∈ label t := Classical.byContradiction fun ht => hi ⟨fun h => (hs h).elim,fun h => (ht h).elim⟩
    rw [ite_eq_right hs,ite_eq_left ht] at h
    exact h.symm

theorem trace_coefficient (hn : Fintype.card I % 2 = 0)
    (s : Finset I) (x : A) (z : F.Z) :
    L (((F.word s)⁻¹).val * (x * z.val)) =
      L (((F.centralExpansion hn).symm x s).val * z.val) := by
  conv_lhs => rw [← F.resolve hn x, Finset.sum_mul, Finset.mul_sum, map_sum]
  rw [Finset.sum_eq_single_of_mem s (Finset.mem_univ _) (by
    intro t _ ht
    rw [mul_assoc (F.word t).val]
    exact F.trace_cross L hL hn ht.symm ((F.centralExpansion hn).symm x t * z))]
  rw [mul_assoc (F.word s).val,Units.inv_mul_cancel_left]

theorem trace_nonempty (hn : Fintype.card I % 2 = 0) {s : Finset I} (hs : s ≠ ∅)
    (z : F.Z) : L ((F.word s).val * z.val) = 0 := by
  have hh := F.trace_cross L hL hn hs.symm z
  simp only [word,Finset.toList_empty, letters_nil, inv_one,Units.val_one,one_mul] at hh
  exact hh

theorem central_nondegenerate (hn : Fintype.card I % 2 = 0)
    (hnd : ∀ x : A, (∀ y : A, L (y*x) = 0) → x = 0)
    (z : F.Z) (hz : ∀ y : F.Z, L (y.val*z.val) = 0) : z = 0 := by
  apply Subtype.ext
  apply hnd
  intro y
  conv_lhs => rw [← F.resolve hn y, Finset.sum_mul,map_sum]
  apply Finset.sum_eq_zero
  intro t _
  rw [mul_assoc]
  by_cases ht : t = ∅
  · subst t
    rw [word,Finset.toList_empty, letters_nil,Units.val_one, one_mul]
    exact hz _
  · exact F.trace_nonempty L hL hn ht ((F.centralExpansion hn).symm y t * z)

end Family
end
end KSFinal
