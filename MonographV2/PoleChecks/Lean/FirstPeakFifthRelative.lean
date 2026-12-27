import FirstPeakFifthEquations
import FirstPeakThinUnitLimit

/-! Normalize the independently controlled shifts, without dividing the seventh or tenth row by an error of unknown order. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Thin.UnitPhase Quartic
variable {K : Type} [Field K] {A : ValuationSubring K}
    {u m f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7 : K}

structure Inputs (A : ValuationSubring K)
    (u m f r z x d q k l p h k0 : K) : Prop where
  un : u≠0
  mn : m≠0
  su : A.valuation u<1
  sm : A.valuation (m/u^3)≤1
  vb : A.valuation k0≤1
  vf : A.valuation (f/u^6)≤1
  vx : A.valuation (x/u^6/m)≤1
  vd : A.valuation (d/m)≤1
  vq : A.valuation (q/m)≤1
  vk : A.valuation (k/u^6/m)≤1
  vl : A.valuation (l/m)≤1
  vp : A.valuation (p/u^6/m)≤1
  vh : A.valuation (h/u^6/m^2)≤1
  nine : reads A (2*q*r) 1
  norm : z*r=d

def Ratio (A : ValuationSubring K) (x u : K) := red A (x/u)
def Short (A : ValuationSubring K) (x u m : K) := red A (x/u^6/m)
def Label (A : ValuationSubring K) (x u m : K) := red A (x/u^6/m^2)

variable (H : Inputs A u m f r z x d q k l p h k0)
  (E : Exact f s r z x d q k l p h j n o k0 t0 t3 t4 t5 t6 t7)
include H

theorem Inputs.msmall : A.valuation m<1 := by
  have mp := H.sm
  rw [map_div₀,div_le_one₀ (A.valuation.pos_iff.mpr (pow_ne_zero _ H.un)),map_pow] at mp
  exact mp.trans_lt (pow_lt_one₀ zero_le H.su (by decide))

theorem Inputs.zz :
    reads A (z/m^2) (2*Ratio A q m*Ratio A d m) := by
  apply unweight H.nine
  rw [show 2*q*r*(z/m^2)=2*(q/m)*(d/m) by rw [←H.norm]; ring]
  exact (reads.of_le H.vq).twice.mul (reads.of_le H.vd)

theorem Inputs.rescale {y : K} {a : ResidueField A} (p : reads A (y/m) a) :
    reads A (y/u^3) (a*Ratio A m (u^3)) := by
  rw [show y/u^3=y/m*(m/u^3) by rw [←mul_div_assoc,div_mul_cancel₀ _ H.mn]]
  exact p.mul (reads.of_le H.sm)

theorem Inputs.compare :
    reads A (z/u^6) (2*Ratio A q m*Ratio A d m*Ratio A m (u^3)^2) := by
  rw [show z/u^6=z/m^2*(m/u^3)^2 by
    rw [div_pow,←mul_div_assoc,div_mul_cancel₀ _ (pow_ne_zero _ H.mn),←pow_mul]]
  exact H.zz.mul (read_pow (reads.of_le H.sm) 2)

include E

theorem ratio [CharZero K] [CharZero (ResidueField A)] (t : reads A t0 (-1/3)) :
    let Z := 2*Ratio A q m*Ratio A d m
    let T := Ratio A m (u^3)^2
    reads A (s/r/u^6) (Ratio A f (u^6)-Ratio A d m^2*T+Z*T/3) := by
  have rn : r≠0 := right_ne_zero_of_mul (A.valuation.ne_zero_iff.mp
    ((unit_read H.nine one_ne_zero).trans_ne one_ne_zero))
  have sm := reads.of_lt H.msmall
  have u0 := reads.of_lt H.su
  have d2 := read_pow (H.rescale (reads.of_le H.vd)) 2
  have x0 : reads A (x/u^3) 0 := by
    have a := ((reads.of_le H.vx).mul sm).mul (read_pow u0 3)
    rw [mul_zero,zero_mul,div_mul_cancel₀ _ H.mn] at a
    convert a using 1
    have un := H.un
    field_simp
  have v := (((reads.of_le H.vf).sub d2).sub (H.compare.mul t)).add
    ((reads.of_le H.vb).mul (read_pow x0 2))
  apply unweight H.nine
  rw [show 2*q*r*(s/r/u^6)=2*q*s/u^6 by field_simp,E.r10]
  convert v using 1 <;> first | ring1 | unfold Ratio; ring

theorem initial [CharZero K] [CharZero (ResidueField A)] (t : reads A t0 (-1/3)) (t' : reads A t4 (-1/27))
    (b : A.valuation t5≤1)
    (v6 : reads A (t6/u^3)
      (-2*Ratio A d (u^3)-Ratio A q (u^3)/3+Ratio A l (u^3)))
    (v7 : reads A (t7/u^3) ((Ratio A l (u^3)-Ratio A d (u^3))/3))
    (R : ResidueField A)
    (v3 : reads A (t3/u^6) (5*Ratio A l (u^3)^2/16+R-4*Ratio A f (u^6)/3-2*Ratio A z (u^6)/9))
    (n0 : reads A (n/u^6) (-2*Ratio A f (u^6)/3))
    (j0 : reads A ((j+p/2)/u^6/m) (5*Ratio A l m^3*Ratio A m (u^3)^2/128+3*Ratio A l m*R/8))
    (top : Ratio A d m≠0 ∨ Ratio A q m≠0 ∨ Short A x u m≠0 ∨ Ratio A l m≠0 ∨
      Short A k u m≠0 ∨ Short A p u m≠0 ∨ Label A h u m≠0) :
    let T := Ratio A m (u^3)^2
    let D := Ratio A d m
    let Q := Ratio A q m
    let Z := 2*Q*D
    let F := Ratio A f (u^6)
    let L := Ratio A l m
    let X := Short A x u m
    let K0 := Short A k u m
    let P := Short A p u m
    let J := Short A j u m
    let V := Label A h u m
    Initial D Q T R F Z L X (F-D^2*T+Z*T/3) K0 P J (-2*F/3) V ∧
      reads A (j/u^6/m) J := by
  intro T D Q Z F L X K0 P J V
  have d0 : reads A (d/m) D := reads.of_le H.vd
  have q0 : reads A (q/m) Q := reads.of_le H.vq
  have x0 : reads A (x/u^6/m) X := reads.of_le H.vx
  have t0' : reads A (m/u^3) (Ratio A m (u^3)) := reads.of_le H.sm
  have k1 : reads A (k/u^6/m) K0 := reads.of_le H.vk
  have l0 : reads A (l/m) L := reads.of_le H.vl
  have p0 : reads A (p/u^6/m) P := reads.of_le H.vp
  have h0 : reads A (h/u^6/m^2) V := reads.of_le H.vh
  have f0 : reads A (f/u^6) F := reads.of_le H.vf
  have z0 : reads A (z/m^2) Z := H.zz
  have s0 := ratio H E t
  have dl : Ratio A d (u^3)=D*Ratio A m (u^3) := (H.rescale d0).2
  have ql : Ratio A q (u^3)=Q*Ratio A m (u^3) := (H.rescale q0).2
  have ll : Ratio A l (u^3)=L*Ratio A m (u^3) := (H.rescale l0).2
  have zl : Ratio A z (u^6)=Z*T := H.compare.2
  rw [dl,ql,ll] at v6
  rw [ll,dl] at v7
  rw [ll,zl] at v3
  have mn := H.mn
  have un := H.un
  have m0 := reads.of_lt H.msmall
  have a0 := read_pow (reads.of_lt H.su) 6
  have a : reads A ((j-p)/u^6/m)
      (K0+L*F-2*X-2*D*F+Q*(-2*F/3)+Z*T*(L-D)/3) := by
    rw [E.r7]
    convert (((((k1.add (l0.mul f0)).sub x0.twice).sub (d0.twice.mul f0)).add
      (q0.mul n0)).add ((z0.mul t0').mul v7)) using 1 <;> (try dsimp only [T,F]) <;> field_simp
  have j1 : reads A (j/u^6/m) (K0+L*F-2*X-2*D*F+Q*(-2*F/3)+Z*T*(L-D)/3+P) := by
    convert a.add p0 using 1
    ring
  have j2 : reads A (j/u^6/m) J := reads.of_le j1.1
  have rn : r≠0 := right_ne_zero_of_mul (A.valuation.ne_zero_iff.mp
    ((unit_read H.nine one_ne_zero).trans_ne one_ne_zero))
  have i0 : L=3*D+2*Q := by
    have y := ((triple d0).add q0.twice).sub ((z0.mul m0).mul (reads.of_le b))
    have y' : reads A (l/m) (3*D+2*Q) := by
      rw [E.r5]
      convert y using 1
      · field_simp
      ring
    exact l0.2.symm.trans y'.2
  refine ⟨⟨rfl,i0,rfl,?_,?_,rfl,?_,?_,?_,?_,top⟩,j2⟩
  · have y : reads A (x/u^6/m) (D*(F-D^2*T+Z*T/3)) := by
      rw [E.rx]
      convert d0.mul s0 using 1
      rw [E.rd]
      field_simp
    exact x0.2.symm.trans y.2
  · have y := ((triple x0).add (q0.twice.mul f0)).sub ((z0.mul t0').mul v6)
    have e : reads A (k/u^6/m) (3*X+2*Q*F+Z*T*(2*D-L+Q/3)) := by
      rw [E.r6]
      convert y using 1 <;> (try dsimp only [T]) <;> field_simp
      ring
    exact k1.2.symm.trans e.2
  · have eq := j2.twice.add p0
    rw [show 2*(j/u^6/m)+p/u^6/m=2*((j+p/2)/u^6/m) by ring] at eq
    have hd := eq.2.symm.trans j0.twice.2
    change 2*J+P=2*(5*L^3*T/128+3*L*R/8) at hd
    linear_combination hd/2
  · exact sub_eq_iff_eq_add.mpr j1.2
  · have r0 := (((x0.twice.mul d0).add (z0.mul n0)).add
      ((z0.mul H.compare).mul t')).add
        ((((z0.mul x0).mul p0).mul (reads.of_le H.vb)).mul (a0.mul (read_pow m0 2)))
    have u0 : reads A (q*p/u^6/m^2)
        (2*X*D+Z*(-2*F/3)-Z^2*T/27) := by
      rw [E.r11]
      convert r0 using 1 <;> (try dsimp only [T,F,Z,D,Q]) <;> field_simp
      ring
    have m1 : reads A (q*p/u^6/m^2) (Q*P) := by convert q0.mul p0 using 1;ring
    exact m1.2.symm.trans u0.2
  have u0 := ((x0.twice.twice.mul d0).add (q0.mul (j2.twice.sub p0))).sub (z0.mul v3)
  have e : reads A (h/u^6/m^2)
      (4*X*D+Q*(2*J-P)-Z*(5*L^2*T/16-4*F/3+R-2*Z*T/9)) := by
    rw [E.r3]
    convert u0 using 1 <;> (try dsimp only [T,F]) <;> field_simp <;> ring
  exact h0.2.symm.trans e.2

#print axioms Inputs.msmall
#print axioms Inputs.zz
#print axioms ratio
#print axioms initial
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Control the ninth error prior to division by the linear shift. This is the estimate needed in the smaller quotient case. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
open Tail
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Fifth
set_option maxHeartbeats 11000000
set_option maxRecDepth 64000
open Thin.UnitPhase Quartic
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {Y : K[X]} {w : RowInput K} {ρ u m : K}

namespace Context
variable (h : Context A Y w ρ u m)
include h
theorem inputs :
    let z := w.t⁻¹
    let d := Thin.input Y w z
    Inputs A u m w.f w.r z (z*w.s) (z*w.r) (z^2*w.c)
      (3*Y.coeff 30-8*w.a) (3*Y.coeff 29-8*w.b) (entry Y w)
      (hOf Y (sectionT Y w)) (d.W.coeff 2) := by
  intro z d
  have a : d.T=sectionT Y w := original_prefix h.model.center w _ _ _ _
  have mp := A.valuation.pos_iff.mpr h.mn
  have vx : A.valuation (z*w.s/u^6/m^1)≤1 := h.normalize 2
  have vp : A.valuation (entry Y w/u^6/m^1)≤1 := h.normalize 5
  rw [pow_one] at vx vp
  refine ⟨h.un,h.mn,h.su,h.bounds.2.2.1,?_,h.truncate.ok 6,vx,?_,?_,
    h.bounds.1,h.bounds.2.1,vp,h.normalize 6,h.nine,rfl⟩
  · rw [Division.W,a]
    exact (h.model.all_integral h.hc).2.2.1 2
  · rw [map_div₀,div_le_one₀ mp];exact h.dBound
  rw [map_div₀,div_le_one₀ mp];exact h.qBound

theorem control : A.valuation ((2*((w.t⁻¹)^2*w.c)*w.r-1)/m^2)≤1 := by
  let v := A.valuation
  let z := w.t⁻¹
  let x := z*w.s
  let d := z*w.r
  let q := z^2*w.c
  let T := sectionT Y w
  let V := vOf Y T
  let W := wOf Y T
  let L := lOf Y T
  let P := pOf Y T
  let O := Y%ₘT
  let b := h.model
  let u9 := e9 T V W P O z x d
  have small := h.inputs.msmall
  have ub : v u^6≤1 := pow_le_one₀ zero_le h.su.le
  have xx : v x≤v m := by
    have e : v x≤v u^6*v m^1 := h.major 2
    rw [pow_one] at e
    exact e.trans (mul_le_of_le_one_left zero_le ub)
  have pp : v (P.coeff 11)≤v m := by
    have e : v (P.coeff 11)≤v u^6*v m^1 := h.major 5
    rw [pow_one] at e
    exact e.trans (mul_le_of_le_one_left zero_le ub)
  obtain ⟨a,i,j,k,l,o⟩ := b.all_integral h.hc
  have lift {M : K[X]} (e : ∀ n,v (M.coeff n)≤1) :
      (parityGrade v 1).Good M := fun n => ⟨e n,fun _ => e n⟩
  have gr : Integral v 1 T V W L P O := ⟨lift a,lift i,lift j,lift k,lift l,lift o⟩
  have bv : v u9≤1 := (gr.upper_errors le_rfl
    (h.zBound.trans (pow_le_one₀ zero_le small.le)) (xx.trans small.le)
    (h.dBound.trans small.le)).2.2
  have eq := ((Tenth.top b).normalized (inv_mul_cancel₀ h.inv)).2.2
  change 0=z*u9-L.coeff 5+2*q*w.r-q*V.coeff 6*P.coeff 11-
    W.coeff 1*x^2+2*V.coeff 6*x*d at eq
  rw [show L.coeff 5=w.g from (sectionT_ok b.center w).L5,h.ng] at eq
  have e : 2*q*w.r-1=q*V.coeff 6*P.coeff 11+W.coeff 1*x^2-
      2*V.coeff 6*x*d-z*u9 := by linear_combination -eq
  have mul {p r : K} (a : v p≤1) (b : v r≤v m) : v (p*r)≤v m := by
    rw [map_mul]
    exact (mul_le_of_le_one_left zero_le a).trans b
  have sqr {p r : K} (a : v p≤v m) (b : v r≤v m) : v (p*r)≤v m^2 := by
    rw [map_mul,sq]
    exact mul_le_mul a b zero_le zero_le
  rw [map_div₀,div_le_one₀ (v.pos_iff.mpr (pow_ne_zero _ h.mn)),map_pow,e]
  apply v.map_sub_le
  · apply v.map_sub_le
    · apply v.map_add_le
      · rw [mul_comm q]
        exact sqr (mul (i 6) h.qBound) pp
      rw [sq,←mul_assoc]
      exact sqr (mul (j 1) xx) xx
    exact sqr (mul (Six.times_bounded _ (by simpa only [Nat.cast_ofNat] using (h.hc.integer_unit 2 (by decide)).le)
        (i 6)) xx) h.dBound
  rw [map_mul]
  exact (mul_le_of_le_one_right zero_le bv).trans h.zBound

theorem shifted (qmax : A.valuation ((w.t⁻¹)^2*w.c)=A.valuation m) :
    A.valuation ((w.s-w.f*w.r)/m)≤1 := by
  let _ : CharZero (ResidueField A) := residual_charZero h.hc
  let z := w.t⁻¹
  let q := z^2*w.c
  let d := z*w.r
  let x := z*w.s
  let D := Thin.input Y w z
  let O := Calc.observations D z q
  let v := A.valuation
  have e : v (O 0/((u:K)^0))≤1 := (h.truncate.result h.hc 0).1
  rw [pow_zero,div_one] at e
  have k := h.inputs
  have p := h.equations.r10
  have m0 := h.control
  have zn := v.pos_iff.mpr h.mn
  have eq : (2*q/m)*((w.s-w.f*w.r)/m)=
      -(d/m)^2-z/m^2*O 0+D.W.coeff 2*(x/m)^2-w.f*((2*q*w.r-1)/m^2) := by
    change 2*q*w.s=w.f-d^2-z*O 0+D.W.coeff 2*x^2 at p
    linear_combination p/m^2
  have xx : v (x/m)≤1 := by
    have t : v x≤v u^6*v m^1 := h.major 2
    rw [pow_one] at t
    rw [map_div₀,div_le_one₀ zn]
    exact t.trans (mul_le_of_le_one_left zero_le (pow_le_one₀ zero_le h.su.le))
  have a : v (2*q/m)=1 := by
    rw [map_div₀,map_mul,show v 2=1 by simpa only [Nat.cast_ofNat] using h.hc.integer_unit 2 (by decide),
      one_mul,qmax,div_self zn.ne']
  rw [←one_mul (v ((w.s-w.f*w.r)/m)),←a,←map_mul,eq,a]
  exact v.map_sub_le (v.map_add_le (v.map_sub_le (by
        rw [Valuation.map_neg,map_pow];exact pow_le_one₀ zero_le k.vd)
        (Six.times_bounded _ k.zz.1 e))
      (Six.times_bounded _ k.vb (by rw [map_pow];exact pow_le_one₀ zero_le xx)))
    (Six.times_bounded _ h.model.f m0)

#print axioms inputs
#print axioms control
#print axioms shifted
end Context
end Fifth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
