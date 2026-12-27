import SevenActualShiftFormula
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Original scale homogeneity of one binomial coefficient term. This
uses nonnegative natural exponents only, including s=0; no division. -/
theorem sevenScaleSignedTerm (N i j:ℕ) (hi:i ≤ j) (hj:2*j ≤ N) (s c a:ℝ):
    s^(N-2*i)*(a*(-c)^(j-i))=
      (s^(N-2*j)*a)*(-(c*s^2))^(j-i):=by
  have hp:s^(N-2*j)*(s^2)^(j-i)=s^(N-2*i):=by
    rw [←pow_mul,←pow_add]
    congr 1
    omega
  rw [←neg_mul,mul_pow]
  calc
    _=(s^(N-2*j)*(s^2)^(j-i))*(a*(-c)^(j-i)):=by rw [hp]
    _=_:=by ring

/-- Exact scale homogeneity for the original translated coefficient.
D=20,N=44 gives the even block; D=18,N=43 gives the normalized odd
block. The two high rows and all original retained terms are included. -/
theorem sevenTranslatedBlock_scale_coeff (D i N:ℕ) (v:ℕ → ℝ) (a c δ s:ℝ)
    (hi:i ≤ D) (hN:2*(D+2) ≤ N):
    s^(N-2*i)*(sevenTranslatedBlock D v a c δ).coeff i=
      (sevenTranslatedBlock D (fun j=>s^(N-2*j)*v j)
        (s^(N-2*(D+2))*a) (c*s^2) (s^(N-2*(D+1))*δ)).coeff i:=by
  rw [sevenTranslatedBlock_coeff _ _ _ _ _ _ hi,sevenTranslatedBlock_coeff _ _ _ _ _ _ hi]
  unfold sevenTranslatedShift
  have hsum:
      s^(N-2*i)*(∑ j∈sevenHigherRows D i,v j*(Nat.choose j i:ℝ)*(-c)^(j-i))=
      ∑ j∈sevenHigherRows D i,(s^(N-2*j)*v j)*(Nat.choose j i:ℝ)*(-(c*s^2))^(j-i):=by
    rw [Finset.mul_sum]
    apply Finset.sum_congr rfl
    intro j hj
    have hj1:i<j:=(Finset.mem_filter.mp hj).2
    have hj2:j ≤ D:=Nat.le_of_lt_succ (Finset.mem_range.mp (Finset.mem_filter.mp hj).1)
    have ht:=sevenScaleSignedTerm N i j hj1.le (by omega) s c (v j*(Nat.choose j i:ℝ))
    linear_combination ht
  have ht:=sevenScaleSignedTerm N i (D+2) (by omega) hN s c
    (a*((D+1-i:ℕ):ℝ)*(Nat.choose (D+2) i:ℝ))
  have hd:=sevenScaleSignedTerm N i (D+1) (by omega) (by omega) s c
    (δ*(Nat.choose (D+1) i:ℝ))
  rw [mul_add,mul_add,mul_sub,hsum]
  linear_combination -ht+hd

#print axioms sevenTranslatedBlock_scale_coeff
end
end ChapterSixVolume
