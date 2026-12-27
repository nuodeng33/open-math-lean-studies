import FirstPeakOcticJetReciprocalTop
import SixthBranchQuotients
import FirstPeakCubic
import FirstPeakOcticPairedReciprocalForm
import FirstPeakOcticSampling

/-! An arbitrary free P₁₁ carries all dependence on the section. Once P₁₁ is held fixed the three weighted high rows and the seven low rows are polynomial in the reciprocal coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

variable {R S : Type} [CommRing R] [CommRing S]

def vector (d : Division R) (z k : R) : Fin 11 → R :=
  ![0,d.rev z 6+k*d.F,d.rev z 5+k*d.G,d.rev z 3+k*(d.L.coeff 3-d.P),
    d.projected 11,d.projected 10,d.projected 9,d.projected 7,d.projected 6,
    d.projected 5,d.projected 3]

theorem vector_map [Nontrivial R] (φ : R →+* S) (d : Division R) (hy : Centered d.Y 32)
    (ht : Centered d.T 12) (z k : R) :
    φ ∘ vector d z k=vector (d.transport φ) (φ z) (φ k) := by
  have a : (d.transport φ).F=φ d.F := rfl
  have b : (d.transport φ).G=φ d.G := rfl
  have c : (d.transport φ).P=φ d.P := rfl
  funext i
  fin_cases i <;> simp [vector,a,b,c,Division.reversed φ hy ht,Division.projection φ hy ht,
    Division.l' φ hy ht,coeff_map]

variable [Algebra ℚ R] [Algebra ℚ S]
def expressed (y : R[X]) (w : RowInput R) (p z k : R) (i : Fin 11) :=
  adjusted (y.coeff 30) (y.coeff 29) (vector (trial y w p) z k) i.val

theorem expressed_map [Nontrivial R] (φ : R →ₐ[ℚ] S) {y : R[X]} (hy : Centered y 32)
    (w : RowInput R) (p z k : R) (i : Fin 11) :
    φ (expressed y w p z k i)=
      expressed (y.map φ.toRingHom) (mapInput φ w) (φ p) (φ z) (φ k) i := by
  rw [expressed,expressed,adjust_map,coeff_map,coeff_map,←trial_map φ hy]
  have e := vector_map φ.toRingHom (trial y w p) hy (prefix_top _ _ _) z k
  exact congrArg (fun r => adjusted (φ (y.coeff 30)) (φ (y.coeff 29)) r i.val) e

variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K}
    {p z k : K}

theorem read_prefix (hy : Centered y 32) (w : RowInput K) :
    3*hOf y (T3 y w)=Force.valueH y w := by
  rw [←section_h hy w,(actual_second_H_constant hy w).2.2.2.2]
  unfold Force.valueH Force.signal Force.evenHead Force.oddHead
  ring

theorem read_vector (hy : Centered y 32) (hz : z*w.x=1) (hp : p=w.x*hOf y (T3 y w))
    (hk : k=z^3*w.u) (i : Fin 11) (hi : i≠0) :
    vector (trial y w p) z k i=
      (if i.val<4 then z^3 else 1)*rows y w i := by
  have eq := recovers_section y w
  have r (j : ℕ) (hj : 4<j ∨ j=3) :
      (trial y w p).rev z j=z^3*(secS y (Constant.seed w)).coeff j := by
    rw [trial,hp,eq]
    exact Constant.reciprocal_eq hy w hz j hj
  have l (j : ℕ) (hj : 4<j ∨ j=3) :
      (trial y w p).projected j=(secRsub y w).coeff j := by
    have c := cut_correction (W:=secW y w) (v_top hy (section_center y w)) w.x w.u j hj
    change cut (secV y w) j (secC y w)=0 at c
    rw [cut,(secC_center hy w).top,one_mul] at c
    rw [trial,hp,eq,secRsub,coeff_sub,coeff_C_mul,sub_eq_zero.mp c]
    rfl
  obtain ⟨u,v,t⟩ := u_displacement_slots hy w
  have e : (trial y w p).L.coeff 3=(lOf y (sectionT y w)).coeff 3 := by
    rw [trial,hp,eq];rfl
  have e' : (trial y w p).P=w.x*hOf y (sectionT y w) := by
    rw [section_h hy];exact hp
  fin_cases i
  · exact False.elim (hi rfl)
  · change (trial y w p).rev z 6+k*w.f=z^3*(secS y w).coeff 6
    rw [r _ (by decide),u,hk]
    change z^3*(secS y (Constant.seed w)).coeff 6+z^3*w.u*w.f=
      z^3*((secS y (Constant.seed w)).coeff 6+w.f*w.u)
    ring
  · change (trial y w p).rev z 5+k*w.g=z^3*(secS y w).coeff 5
    rw [r _ (by decide),v,hk]
    change z^3*(secS y (Constant.seed w)).coeff 5+z^3*w.u*w.g=
      z^3*((secS y (Constant.seed w)).coeff 5+w.g*w.u)
    ring
  · change (trial y w p).rev z 3+k*((trial y w p).L.coeff 3-(trial y w p).P)=
      z^3*(secS y w).coeff 3
    rw [r _ (by decide),t,hk,e,e']
    unfold Constant.seed
    ring
  · rw [ite_eq_right (by decide),one_mul];exact l 11 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 10 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 9 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 7 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 6 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 5 (by decide)
  · rw [ite_eq_right (by decide),one_mul];exact l 3 (by decide)

theorem read_expressed (hy : Centered y 32) (hz : z*w.x=1) (hp : p=w.x*hOf y (T3 y w))
    (hk : k=z^3*w.u) (i : Fin 11) (hi : i≠0) :
    expressed y w p z k i=(if i.val<4 then z^3 else 1)*row y w i.val := by
  have e (j : Fin 11) (hj : j≠0) := read_vector hy hz hp hk j hj
  fin_cases i
  · exact False.elim (hi rfl)
  · exact e 1 (by decide)
  · exact e 2 (by decide)
  · norm_num [row,adjusted,expressed,e 3 (by decide),e 1 (by decide),e 2 (by decide)]
    ring
  · exact e 4 (by decide)
  · exact e 5 (by decide)
  · exact e 6 (by decide)
  · norm_num [row,adjusted,expressed,e 7 (by decide),e 5 (by decide),e 6 (by decide)]
  · exact e 8 (by decide)
  · exact e 9 (by decide)
  · norm_num [row,adjusted,expressed,e 10 (by decide),e 8 (by decide),e 9 (by decide)]

#print axioms vector_map
#print axioms expressed_map
#print axioms read_prefix
#print axioms read_vector
#print axioms read_expressed
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The scalar J is held fixed along the line H = z J. Both the exact expression and the explicit principal part become polynomials over the valued field, including z = 0. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

open Residual.Paired
variable {K : Type} [Field K] [CharZero K]
    {y : K[X]} {w : RowInput K} {z : K}

def vary (w : RowInput K) (z k : K) := {w with x:=z⁻¹,u:=k*z⁻¹^3}
def path (y : K[X]) (w : RowInput K) (J z : K) :=
  moved y (J*z-Force.valueH y w)

def extendPoint (q : Paired.Point K) : Paired.Point K[X] :=
  ⟨C q.x,C q.t,C q.c,C q.v,C q.u,C q.a,C q.f,C q.s,C q.b,C q.g,C q.r,C q.n,C q.P,C q.Q,C q.L,C q.Z⟩

def gapPoly (y : K[X]) (w : RowInput K) (J k : K) (i : Fin 11) : K[X] :=
  54*expressed (moved (y.map C) (C J*X-C (Force.valueH y w))) (mapInput (rat C) w)
    (C (J/3)) X (C k) i-
    flux (extendPoint (principal (bare y w))) X (C J) (C k) 1 i

theorem eval_gap (hy : Centered y 32) (w : RowInput K) (J k : K) (i : Fin 11) (z : K) :
    (gapPoly y w J k i).eval z =
      54*expressed (path y w J z) w (J/3) z k i-
        flux (principal (bare y w)) z J k 1 i := by
  let f := evalRingHom z
  let g := rat f
  let s := moved (y.map C) (C J*X-C (Force.valueH y w))
  have e (x : K) : f (C x)=x := eval_C
  have t : f X=z := eval_X
  have eq : f.comp C=RingHom.id K := RingHom.ext fun x => e x
  have a : mapInput g (mapInput (rat C) w)=w := by
    simp only [mapInput,g,rat,AlgHom.coe_mk,e]
  have b (q : Paired.Point K) : Paired.move f (extendPoint q)=q := by
    simp only [Paired.move,extendPoint,e]
  have d : s.map f=path y w J z := by
    simp only [s,path,moved,Polynomial.map_add,map_map,eq,map_id,Polynomial.map_mul,
      map_C,Polynomial.map_pow,map_X]
    simp only [map_sub,map_mul,e,t]
  have hs : Centered s 32 := center (actual_centered_map C hy) _
  have r := expressed_map g hs (mapInput (rat C) w) (C (J/3)) X (C k) i
  change f (expressed s (mapInput (rat C) w) (C (J/3)) X (C k) i)=
    expressed (s.map f) (mapInput g (mapInput (rat C) w)) (f (C (J/3))) (f X) (f (C k)) i at r
  rw [d,a,e,t,e] at r
  change f (54*expressed s (mapInput (rat C) w) (C (J/3)) X (C k) i-
    flux (extendPoint (principal (bare y w))) X (C J) (C k) 1 i)=_
  rw [map_sub,map_mul,map_ofNat,r,flux_move,b,t,e,e,map_one]

theorem prescribed (hy : Centered y 32) (w : RowInput K) (J k : K) (nz : z≠0) :
    J/3=(vary w z k).x*hOf (path y w J z) (T3 (path y w J z) (vary w z k)) := by
  have a := read_prefix (center hy (J*z-Force.valueH y w)) (vary w z k)
  have b : Force.valueH (path y w J z) (vary w z k)=J*z := by
    unfold path Force.valueH
    rw [signal]
    simp only [vary,Force.evenHead,Force.oddHead,unaltered _ _ (by decide : (30:ℕ)≠27),
      unaltered _ _ (by decide : (29:ℕ)≠27)]
    ring
  have q : 3*hOf (path y w J z) (T3 (path y w J z) (vary w z k))=J*z := a.trans b
  change J/3=z⁻¹*_
  field_simp
  linear_combination -q

#print axioms eval_gap
#print axioms prescribed
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
