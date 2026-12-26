import SixSourceTranslation
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 12000

def sixSourceOmega (u:ℕ→ℝ) (c γ:ℝ):ℝ:=u 27/γ-14*c
def sixSourceQ (u:ℕ→ℝ) (c γ:ℝ):ℝ:=u 25/γ-13*c*sixSourceOmega u c γ-91*c^2

theorem sixSourceDelta_eq (u:ℕ→ℝ) (γ:ℝ) (hg:γ≠0):
    sixSourceOmega u (u 30/16) γ=(u 27-(7/8:ℝ)*u 30*γ)/γ:=by
  unfold sixSourceOmega
  (field_simp; ring)

theorem sixSourceLambda_eq (u:ℕ→ℝ) (γ:ℝ) (hg:γ≠0):
    sixSourceQ u (u 30/16) γ=
      (u 25-(13/16:ℝ)*u 30*(u 27-(7/8:ℝ)*u 30*γ)-(91/256:ℝ)*(u 30)^2*γ)/γ:=by
  unfold sixSourceQ sixSourceOmega
  (field_simp; ring)

/-- Top-row cancellation for every actual even constrained index.
This is a short finite identity about binomial integers, independent
from the much larger fixed-point graph or its numeric certificate. -/
theorem sixEvenTopElim (i:Fin 15) (c:ℝ):
    (16*c)*(Nat.choose 15 i.val:ℝ)*(-c)^(15-i.val) +
      (Nat.choose 16 i.val:ℝ)*(-c)^(16-i.val)=
    -((15-i.val:ℕ):ℝ)*(Nat.choose 16 i.val:ℝ)*(-c)^(16-i.val):=by
  fin_cases i <;> norm_num [Nat.choose] <;> ring

/-- The simultaneous two upper odd-row elimination, including the
actual q and Omega terms of B-THREE-32 (2). -/
theorem sixOddTopElim (i:Fin 12) (c Ω q:ℝ):
    (q+13*c*Ω+91*c^2)*(Nat.choose 12 i.val:ℝ)*(-c)^(12-i.val) +
      (Ω+14*c)*(Nat.choose 13 i.val:ℝ)*(-c)^(13-i.val) +
      (Nat.choose 14 i.val:ℝ)*(-c)^(14-i.val)=
    (Nat.choose 12 i.val:ℝ)*q*(-c)^(12-i.val)-
      (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ)*Ω*(-c)^(13-i.val)+
      (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(-c)^(14-i.val):=by
  fin_cases i <;> norm_num [Nat.choose] <;> ring

theorem six_source_even_eliminated (u:ℕ→ℝ) (c:ℝ) (i:Fin 15)
    (h32:u 32=1) (h30:u 30=16*c):
    (sixSourceShiftEven u c).coeff i.val=
      (∑ m∈Finset.range 15,u (2*m)*(m.choose i.val:ℝ)*(-c)^(m-i.val))-
      (15-i.val:ℕ)*(Nat.choose 16 i.val:ℝ)*(-c)^(16-i.val):=by
  rw [six_source_even_coeff,Finset.sum_range_succ,Finset.sum_range_succ]
  norm_num only [Nat.reduceMul,h32,h30,one_mul]
  have h:=sixEvenTopElim i c
  linear_combination h

theorem six_source_odd_eliminated (u:ℕ→ℝ) (c γ:ℝ) (i:Fin 12)
    (h29:u 29=γ) (h31:u 31=0) (hg:γ≠0):
    (sixSourceShiftOdd u c γ).coeff i.val=
      (∑ m∈Finset.range 12,(u (2*m+1)/γ)*(m.choose i.val:ℝ)*(-c)^(m-i.val))+
      (Nat.choose 12 i.val:ℝ)*(sixSourceQ u c γ)*(-c)^(12-i.val)-
      (12-i.val:ℕ)*(Nat.choose 13 i.val:ℝ)*(sixSourceOmega u c γ)*(-c)^(13-i.val)+
      (Nat.choose 14 i.val:ℝ)*(Nat.choose (13-i.val) 2:ℝ)*(-c)^(14-i.val):=by
  rw [six_source_odd_coeff,Finset.sum_range_succ,Finset.sum_range_succ,
    Finset.sum_range_succ,Finset.sum_range_succ]
  norm_num only [Nat.reduceMul,Nat.reduceAdd,h29,h31,div_self hg,zero_div,zero_mul,add_zero,one_mul]
  have h27:u 27/γ=sixSourceOmega u c γ+14*c:=by unfold sixSourceOmega;ring
  have h25:u 25/γ=sixSourceQ u c γ+13*c*sixSourceOmega u c γ+91*c^2:=by
    unfold sixSourceQ;ring
  rw [h27,h25]
  have h:=sixOddTopElim i c (sixSourceOmega u c γ) (sixSourceQ u c γ)
  linear_combination h

#print axioms sixSourceDelta_eq
#print axioms sixSourceLambda_eq
#print axioms six_source_even_eliminated
#print axioms six_source_odd_eliminated
end
end ChapterSixVolume
