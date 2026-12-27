import SevenTranslation
import Mathlib.Algebra.Polynomial.Taylor
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Coefficient readout of a translated polynomial in a chosen full
degree range. The coefficients below the target row cannot contribute. -/
theorem sevenTaylorCoeffRange (f:Polynomial ℝ) (r:ℝ) (D i:ℕ)
    (hdeg:f.natDegree≤D):
    (taylor r f).coeff i=
      ∑ j∈Finset.range (D+1),f.coeff j*(Nat.choose j i:ℝ)*r^(j-i):=by
  have hrep:f=∑ j∈Finset.range (D+1),monomial j (f.coeff j):=by
    calc
      f=∑ j∈Finset.range (f.natDegree+1),monomial j (f.coeff j):=f.as_sum_range
      _=∑ j∈Finset.range (D+1),monomial j (f.coeff j):=by
        apply Finset.sum_subset (Finset.range_mono (Nat.succ_le_succ hdeg))
        intro j _ hj
        have h:f.natDegree<j:=by
          simpa only [Finset.mem_range,not_lt,Nat.succ_le_iff] using hj
        rw [coeff_eq_zero_of_natDegree_lt h,monomial_zero_right]
  conv_lhs => rw [hrep]
  rw [map_sum,finsetSum_coeff]
  simp only [taylor_monomial,coeff_C_mul,coeff_X_add_C_pow]
  apply Finset.sum_congr rfl
  intro j _
  ring

/-- Exact inverse translation on retained upper rows. Lower unretained
coefficients never influence the row i≥lo, so no free readout is fixed. -/
theorem sevenTaylorUndoRetained (f:Polynomial ℝ) (r:ℝ) (D lo i:ℕ)
    (hdeg:f.natDegree ≤ D) (hli:lo ≤ i):
    (∑ j∈Finset.Icc lo D,(taylor (-r) f).coeff j*(Nat.choose j i:ℝ)*r^(j-i))=f.coeff i:=by
  have hdeg':(taylor (-r) f).natDegree≤D:=by simpa only [natDegree_taylor] using hdeg
  have h:=sevenTaylorCoeffRange (taylor (-r) f) r D i hdeg'
  rw [taylor_taylor,add_neg_cancel,taylor_zero] at h
  rw [h]
  apply Finset.sum_subset
  · intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · intro j hj hn
    have hD:j≤D:=Nat.le_of_lt_succ (Finset.mem_range.mp hj)
    have hjl:j<lo:=by
      by_contra! hh
      exact hn (Finset.mem_Icc.mpr ⟨hh,hD⟩)
    rw [Nat.choose_eq_zero_of_lt (hjl.trans_le hli),Nat.cast_zero,mul_zero,zero_mul]

#print axioms sevenTaylorCoeffRange
#print axioms sevenTaylorUndoRetained
end
end ChapterSixVolume
