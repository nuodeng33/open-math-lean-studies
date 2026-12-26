import SixthReciprocalTruncation
import SecondOriginalTopCoeffs

namespace MultiplicationBudget.BRowBridge
open Polynomial OrderedB
noncomputable section
set_option maxHeartbeats 1000000
variable {R:Type} [CommRing R] [Nontrivial R]

omit [Nontrivial R] in
/-- Actual centered polynomial top two nontrivial coefficients add under
multiplication. This keeps the first-direction nilpotents. -/
theorem finite_centered_mul_offset23 {P Q:R[X]} {m n:ℕ}
    (hp:Centered P m) (hq:Centered Q n) (hm:3≤m) (hn:3≤n):
    (P*Q).coeff (m+n-2)=P.coeff (m-2)+Q.coeff (n-2) ∧
    (P*Q).coeff (m+n-3)=P.coeff (m-3)+Q.coeff (n-3):=by
  constructor
  · rw [coeff_mul_top_two hp.degree.le hq.degree.le (by omega) (by omega),
      hp.top,hq.top,hp.prev (by omega),hq.prev (by omega)]
    ring
  · rw [coeff_mul_top_three hp.degree.le hq.degree.le hm hn,
      hp.top,hq.top,hp.prev (by omega),hq.prev (by omega)]
    ring

theorem finite_centered_div_offset23 {P Q:R[X]} {m n:ℕ}
    (hp:Centered P m) (hq:Centered Q n) (hn:3≤n) (hgap:4≤m-n):
    (P/ₘQ).coeff (m-n-2)=P.coeff (m-2)-Q.coeff (n-2) ∧
    (P/ₘQ).coeff (m-n-3)=P.coeff (m-3)-Q.coeff (n-3):=by
  have hH:=div_centered hp hq (by omega) (by omega)
  have hR:=rem_bound (p:=P) hq.monic hq.degree (by omega : 0<n)
  have hmul:=finite_centered_mul_offset23 hq hH hn (by omega)
  have hsum:n+(m-n)=m:=by omega
  rw [hsum] at hmul
  have hD:=modByMonic_add_div P Q
  have h2:=congrArg (fun p:R[X]=>p.coeff (m-2)) hD
  have h3:=congrArg (fun p:R[X]=>p.coeff (m-3)) hD
  change (P%ₘQ+Q*(P/ₘQ)).coeff (m-2)=P.coeff (m-2) at h2
  change (P%ₘQ+Q*(P/ₘQ)).coeff (m-3)=P.coeff (m-3) at h3
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (P%ₘQ).natDegree<m-2),
    zero_add,hmul.1] at h2
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt (by omega : (P%ₘQ).natDegree<m-3),
    zero_add,hmul.2] at h3
  exact ⟨by linear_combination h2,by linear_combination h3⟩

/-- Leading cubic of the actual reciprocal high remainder. The three
iterated divisions are centered of degrees 12,8,4. This does not expand
any of the actual high or low row polynomial tables. -/
theorem second_finite_reciprocal_leading {Q V U:R[X]}
    (hQ:Centered Q 20) (hV:Centered V 8) (hU:Centered U 4)
    (a b y w:R)
    (hq18:Q.coeff 18=y-a) (hq17:Q.coeff 17=w-b)
    (hv6:V.coeff 6=y-2*a) (hv5:V.coeff 5=w-2*b)
    (hu2:U.coeff 2=2*y-5*a) (hu1:U.coeff 1=2*w-5*b):
    (shiftR3 Q V U).coeff 6=3*y-8*a ∧
      (shiftR3 Q V U).coeff 5=3*w-8*b ∧
      (shiftR3 Q V U).coeff 3=2*U.coeff 1*U.coeff 2-V.coeff 3:=by
  let H0:=shiftH0 Q V
  let H1:=shiftH1 Q V U
  let H2:=shiftH2 Q V U
  have hH0:Centered H0 12:=div_centered hQ hV (by decide) (by decide)
  have hH1:Centered H1 8:=div_centered (hU.mul hH0) hV (by decide) (by decide)
  have hH2:Centered H2 4:=div_centered (hU.mul hH1) hV (by decide) (by decide)
  have C0:=finite_centered_div_offset23 hQ hV (by decide) (by decide)
  change H0.coeff 10=Q.coeff 18-V.coeff 6 ∧ H0.coeff 9=Q.coeff 17-V.coeff 5 at C0
  have C1:=finite_centered_div_offset23 (hU.mul hH0) hV (by decide) (by decide)
  change H1.coeff 6=(U*H0).coeff 14-V.coeff 6 ∧ H1.coeff 5=(U*H0).coeff 13-V.coeff 5 at C1
  have P1:=finite_centered_mul_offset23 hU hH0 (by decide) (by decide)
  change (U*H0).coeff 14=U.coeff 2+H0.coeff 10 ∧ (U*H0).coeff 13=U.coeff 1+H0.coeff 9 at P1
  have C2:=finite_centered_div_offset23 (hU.mul hH1) hV (by decide) (by decide)
  change H2.coeff 2=(U*H1).coeff 10-V.coeff 6 ∧ H2.coeff 1=(U*H1).coeff 9-V.coeff 5 at C2
  have P2:=finite_centered_mul_offset23 hU hH1 (by decide) (by decide)
  change (U*H1).coeff 10=U.coeff 2+H1.coeff 6 ∧ (U*H1).coeff 9=U.coeff 1+H1.coeff 5 at P2
  have e2:H2.coeff 2=U.coeff 2:=by
    rw [C2.1,P2.1,C1.1,P1.1,C0.1,hq18,hv6,hu2]
    ring
  have e1:H2.coeff 1=U.coeff 1:=by
    rw [C2.2,P2.2,C1.2,P1.2,C0.2,hq17,hv5,hu1]
    ring
  have hP:Centered (U*H2) 8:=hU.mul hH2
  have hQ1:U*H2/ₘV=1:=by
    have hq:(U*H2/ₘV).natDegree=0:=by rw [natDegree_divByMonic _ hV.monic,hP.degree,hV.degree]
    have hle:V.degree≤(U*H2).degree:=by
      rw [degree_eq_natDegree hV.monic.ne_zero,degree_eq_natDegree hP.monic.ne_zero,hV.degree,hP.degree]
    have hcoeff:(U*H2/ₘV).leadingCoeff=1:=by
      rw [leadingCoeff_divByMonic_of_monic hV.monic hle]
      exact hP.monic
    have h0:(U*H2/ₘV).coeff 0=1:=by rw [←hq,coeff_natDegree,hcoeff]
    rw [eq_C_of_natDegree_eq_zero hq,h0,C_1]
  have hrem:shiftR3 Q V U=U*H2-V:=by
    change (U*H2)%ₘV=U*H2-V
    have hh:=modByMonic_add_div (U*H2) V
    rw [hQ1,mul_one] at hh
    exact eq_sub_of_add_eq hh
  have P3:=finite_centered_mul_offset23 hU hH2 (by decide) (by decide)
  change (U*H2).coeff 6=U.coeff 2+H2.coeff 2 ∧ (U*H2).coeff 5=U.coeff 1+H2.coeff 1 at P3
  have Plo:(U*H2).coeff 3=2*U.coeff 1*U.coeff 2:=by
    rw [coeff_mul,show Finset.antidiagonal 3={(0,3),(1,2),(2,1),(3,0)} by decide +kernel]
    norm_num [Finset.sum_insert,hU.prev (by decide),hH2.prev (by decide),e1,e2]
    ring
  rw [hrem,coeff_sub,coeff_sub,coeff_sub,P3.1,P3.2,Plo,e2,e1,hu2,hu1,hv6,hv5]
  constructor
  · ring
  · constructor
    · ring
    · rfl

#print axioms second_finite_reciprocal_leading
end
end MultiplicationBudget.BRowBridge
