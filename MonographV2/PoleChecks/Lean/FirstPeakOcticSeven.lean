import FirstPeakOcticLift
import FirstPeakTenthFast
import FirstPoleWideMixedA

/-! The exact seventh coefficient with the shifted constant removed from the quadratic displacement. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Octic
open Tenth Direction Dilation PencilTwist
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Quartic
variable {K : Type} [Field K] {T V W L P O : K[X]}

theorem direct (t D r h : K)
    (hv : Centered V 8) (hw : Centered W 4) (hl : L.natDegree≤6) :
    cut V 7 (linearPart T V W L P t D r h)=
      2*(D*V.coeff 5+r*V.coeff 4+h*r*V.coeff 6)-
        (P.coeff 5+h*P.coeff 7)-2*t*L.coeff 5+T.coeff 6*P.coeff 11 := by
  let B := offset D r
  let A := C t*W+B
  let H := axis h
  let J := C (-(t*P.coeff 11))*X^3+C (-(t*(P.coeff 8-V.coeff 5*P.coeff 11))-r*P.coeff 11)
  have ha : 2*H*B*V=C 2*(C D*(X^2*V)+C r*(X^3*V)+C (h*D)*V+C (h*r)*(X^1*V)) := by
    unfold H B axis offset
    simp only [map_ofNat,map_mul]
    ring
  have hg (Q : K[X]) : (H*Q).coeff 7=Q.coeff 5+h*Q.coeff 7 := by
    rw [show H=X^2+C h by rfl,add_mul,coeff_add,coeff_X_pow_mul',
      ite_eq_left (by decide),coeff_C_mul]
  have hb : B.natDegree≤1 := by unfold B offset;compute_degree!
  have wa : A.natDegree≤4 := (natDegree_add_le (C t*W) B).trans (max_le
    ((natDegree_C_mul_le ..).trans hw.degree.le) (hb.trans (by decide)))
  have he : ((T+A)*(C (P.coeff 11)*X)).coeff 7=T.coeff 6*P.coeff 11 := by
    rw [show (T+A)*(C (P.coeff 11)*X)=C (P.coeff 11)*(X^1*(T+A)) by ring,
      coeff_C_mul,coeff_X_pow_mul',ite_eq_left (by decide),coeff_add,
      coeff_eq_zero_above wa (by decide),add_zero,mul_comm]
  have hj : (H*J).coeff 7=0 := by
    have h3 : J.natDegree≤3 := by unfold J;compute_degree!
    rw [hg,coeff_eq_zero_above h3 (by decide),coeff_eq_zero_above h3 (by decide),
      mul_zero,zero_add]
  have ha0 : (H*A).coeff 7=0 := by
    rw [hg,coeff_eq_zero_above wa (by decide),coeff_eq_zero_above wa (by decide),
      mul_zero,zero_add]
  have ht : ((C (t^2)*W+C (2*t)*B)*H).coeff 7=0 := by
    have hi : (C (t^2)*W+C (2*t)*B).natDegree≤4 := (natDegree_add_le (C (t^2)*W) (C (2*t)*B)).trans (max_le
      ((natDegree_C_mul_le ..).trans hw.degree.le) ((natDegree_C_mul_le ..).trans (hb.trans (by decide))))
    rw [mul_comm,hg,coeff_eq_zero_above hi (by decide),coeff_eq_zero_above hi (by decide),
      mul_zero,zero_add]
  have g : (C (2*t)*H*(A+L)).coeff 7=2*t*L.coeff 5 := by
    rw [mul_assoc,mul_add H,coeff_C_mul,coeff_add,ha0,hg,coeff_eq_zero_above hl (by decide : 6<7),
      mul_zero,add_zero,zero_add]
  rw [cut,hv.prev (by decide),mul_zero,sub_zero]
  change (2*H*B*V-H*P-(C (t^2)*W+C (2*t)*B)*H-C (2*t)*H*(A+L)+
    (T+A)*(C (P.coeff 11)*X)-H*J).coeff 7=_
  rw [coeff_sub,coeff_add,coeff_sub,coeff_sub,coeff_sub,g,ht,hg,he,hj,ha,
    coeff_C_mul,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul,coeff_C_mul,coeff_C_mul,
    coeff_X_pow_mul',ite_eq_left (by decide),coeff_X_pow_mul',ite_eq_left (by decide),
    coeff_X_pow_mul',ite_eq_left (by decide),hv.prev (by decide)]
  ring

variable {A : ValuationSubring K} [CharZero K] {τ t c s r : K}
omit [CharZero K] in
theorem separation (a : Integral A.valuation (A.valuation τ) T V W L P O)
    (hn : τ≠0) (hr : A.valuation r<A.valuation τ)
    (hw : A.valuation (W.coeff 2/2)≤1)
    (e : reads A (2*(c-W.coeff 2/2*s)) (red A (P.coeff 8)))
    (p : A.valuation (P.coeff 11)<A.valuation τ)
    (p7 : A.valuation (P.coeff 7)<A.valuation τ)
    (g : A.valuation (t*L.coeff 5)<A.valuation τ) :
    reads A ((2*((c-W.coeff 2/2*s)*V.coeff 5+r*V.coeff 4+W.coeff 2/2*r*V.coeff 6)-
      (P.coeff 5+W.coeff 2/2*P.coeff 7)-2*t*L.coeff 5+T.coeff 6*P.coeff 11)/τ)
      (-(red A ((P.coeff 5-P.coeff 8*V.coeff 5)/τ))) := by
  have u := reads.odd (i:=5) hn a.v0 (by decide)
  have v := reads.odd (i:=5) hn a.p (by decide)
  have small {x : K} (h : A.valuation x<A.valuation τ) : reads A (x/τ) 0 :=
    reads.of_lt (by rw [map_div₀,div_lt_one₀ (A.valuation.pos_iff.mpr hn)];exact h)
  have x := (small hr).mul (reads.of_le (a.v0 4).1)
  have y := ((reads.of_le hw).mul (small hr)).mul (reads.of_le (a.v0 6).1)
  have z := (((((e.mul u).add (x.add y).twice).sub (v.add ((reads.of_le hw).mul
    (small p7)))).sub (small g).twice).add ((reads.of_le (a.t 6).1).mul (small p)))
  have q := v.sub ((reads.of_le (a.p 8).1).mul u)
  rw [show P.coeff 5/τ-P.coeff 8*(V.coeff 5/τ)=(P.coeff 5-P.coeff 8*V.coeff 5)/τ by ring] at q
  rw [q.2]
  convert z using 1 <;> ring

#print axioms direct
#print axioms separation
end Octic
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
