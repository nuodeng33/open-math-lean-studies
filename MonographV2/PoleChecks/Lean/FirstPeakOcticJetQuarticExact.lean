import FirstPeakOcticJetEquation
import FirstPeakOcticPairedRoofRead
import FirstPeakLayerMap
import FirstPeakTenthQuarticFrame
import FirstPeakOcticJetReciprocalEstimates
import FirstPeakOcticJetVerticalLines

/-! Polynomial model for the seven low slots under two successive changes of scale. The transformation is linear in both homogeneous constant coordinates. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

variable {R S : Type} [CommRing R] [CommRing S]

def project (V : R[X]) (i : ℕ) (p : R[X]) := p.coeff i-p.coeff 8*V.coeff i

def quad (T V W L P O : R[X]) (s r z l k d : R) (i : ℕ) :=
  k*project V i (Wide.lower T V W L P O (z*l) 1 (l*s) (l*r))+
    d*project V i (Wide.slope V L P z 0 s r)

def third (T V W L P O : R[X]) (s r z l k d : R) (i : ℕ) :=
  k*(z*l*project V i (Wide.lower T V W L P O (z*l) 1 (l*s) (l*r))-
    project V i (Wide.cube W 1 (l*s) (l*r)))+
    z*d*project V i (Wide.slope V L P (z*l) 1 (l*s) (l*r))

def family (T V W L P O : R[X]) (s r z l k d : R) : Fin 11 → R :=
  let a := quad T V W L P O s r z l k d
  let b := third T V W L P O s r z l k d
  ![0,0,0,0,a 11,a 10,a 9,a 7,b 6,b 5,b 3]

theorem project_map (f : R →+* S) (V p : R[X]) (i : ℕ) :
    f (project V i p)=project (V.map f) i (p.map f) := by
  rw [project,project,coeff_map,coeff_map,coeff_map,map_sub,map_mul]

theorem family_map (f : R →+* S) (T V W L P O : R[X]) (s r z l k d : R) :
    f ∘ family T V W L P O s r z l k d=family (T.map f) (V.map f) (W.map f)
      (L.map f) (P.map f) (O.map f) (f s) (f r) (f z) (f l) (f k) (f d) := by
  funext i
  fin_cases i <;> simp [family,quad,third,project_map,Wide.lower_map,Wide.slope_map,Wide.cube_map]

variable [Algebra ℚ R] [Algebra ℚ S]
def term (Y B : R) (T V W L P O : R[X]) (s r z l k d : R) (i : Fin 7) :=
  adjusted Y B (family T V W L P O s r z l k d) (bottom i).val

theorem term_map (f : R →ₐ[ℚ] S) (Y B : R) (T V W L P O : R[X])
    (s r z l k d : R) (i : Fin 7) :
    f (term Y B T V W L P O s r z l k d i)=term (f Y) (f B) (T.map f.toRingHom)
      (V.map f.toRingHom) (W.map f.toRingHom) (L.map f.toRingHom) (P.map f.toRingHom)
      (O.map f.toRingHom) (f s) (f r) (f z) (f l) (f k) (f d) i := by
  rw [term,adjust_map,term]
  have e := family_map f.toRingHom T V W L P O s r z l k d
  exact congrArg (fun x => adjusted (f Y) (f B) x (bottom i).val) e

#print axioms project_map
#print axioms family_map
#print axioms term_map
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Two slots at reciprocal weight three and the mixed slot require the full cubic contribution. It cancels at all four earlier indices. The same identities hold at arbitrary samples as well as at the solution. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

variable {K : Type} [Field K]
    {V W T L : K[X]} {s r z l k d : K}

theorem slope_high (V L P : K[X]) (z l s r : K)
    (hl : L.natDegree≤6) (i : ℕ) (hi : 7≤ i) :
    cut V i (Wide.slope V L P (z*l) 1 (l*s) (l*r))=
      l*cut V i (Wide.slope V L P z 0 s r) := by
  have eq : Wide.slope V L P (z*l) 1 (l*s) (l*r)=
      C l*Wide.slope V L P z 0 s r-C 2*L+C (P.coeff 11)*X^3 := by
    simp only [Wide.slope,Wide.B,map_mul,map_zero,map_one,map_ofNat,one_mul,zero_mul]
    ring
  have x : cut V i (X^3)=0 := by
    rw [cut,coeff_X_pow,coeff_X_pow,ite_eq_right (by omega),ite_eq_right (by decide),
      zero_mul,sub_zero]
  have y : cut V i L=0 := by
    rw [cut,coeff_eq_zero_above hl (by omega),coeff_eq_zero_above hl (by decide),
      zero_mul,sub_zero]
  rw [eq,cut_add,cut_sub,cut_scale,cut_scale,cut_scale,x,y,mul_zero,mul_zero,sub_zero,add_zero]

variable (hv : Centered V 8) (hw : Centered W 4)
    (hl : L.natDegree≤6) (nz : z≠0) (nl : l≠0)
include hv hw nz nl

theorem scale (T L P O : K[X]) (s r k d c : K) (e : k*c*z*l^2=d)
    (i : ℕ) (hi : i=3 ∨ 4< i) :
    k*(z*l)^3*cut V i (main T V W L P O (z*l)⁻¹ c (s/z) (r/z))=
      third T V W L P O s r z l k d i := by
  have j := Wide.scale_cut (T:=T) L P O (z*l) (z*l)⁻¹ c (s/z) (r/z) i hi hv hw
  rw [mul_inv_cancel₀ (mul_ne_zero nz nl),show z*l*(s/z)=l*s by field_simp,
    show z*l*(r/z)=l*r by field_simp] at j
  rw [mul_assoc,j,third,←e]
  unfold cut project
  ring

include hl in
theorem scale_quad (T P O : K[X]) (s r k d c : K) (e : k*c*z*l^2=d)
    (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7) :
    k*(z*l)^2*cut V i (main T V W L P O (z*l)⁻¹ c (s/z) (r/z))=
      quad T V W L P O s r z l k d i := by
  have h := scale hv hw nz nl T L P O s r k d c e i (by omega)
  rw [third] at h
  have j : project V i (Wide.cube W 1 (l*s) (l*r))=0 :=
    Tenth.Rescaled.vanish_cube hv hw _ _ _ hi
  have m : project V i (Wide.slope V L P (z*l) 1 (l*s) (l*r))=
      l*project V i (Wide.slope V L P z 0 s r) := slope_high V L P z l s r hl i (by omega)
  rw [j,m] at h
  apply mul_left_cancel₀ (mul_ne_zero nz nl)
  unfold quad
  linear_combination h

#print axioms slope_high
#print axioms scale
#print axioms scale_quad
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! Each transformed polynomial is an exact multiple of one original row on the punctured chart. This identity is valid at the true input and at every integral unit sample. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (row)
variable {K : Type} [Field K] [CharZero K]
    {y : K[X]} {w : RowInput K} {z l d k : K}

def sample (w : RowInput K) (z l c : K) :=
  {w with t:=(z*l)⁻¹,c:=c,s:=w.s/z,r:=w.r/z,u:=0}

theorem project_original (hy : Centered y 32) (w : RowInput K) (i : ℕ) (hi : 4< i ∨ i=3) :
    let T := sectionT y w
    (secRsub y w).coeff i=cut (secV y w) i
      (main T (secV y w) (secW y w) (lOf y T) (pOf y T) (y%ₘT) w.t w.c w.s w.r) := by
  let T := sectionT y w
  have ok : SectionOK y w T := sectionT_ok hy w
  have h9 : (pOf y T).coeff 9=(secV y w).coeff 6*(pOf y T).coeff 11 := by
    rw [ok.P9,ok.P11,mul_assoc];rfl
  have t := (SecondPole.three_low_slots hy ok.cent ok.L7 ok.P10 h9 w.t w.c w.s w.r).2.2.2
  have j := cut_correction (W:=secW y w) (v_top hy (section_center y w)) w.x w.u i hi
  change cut (secV y w) i (secC y w)=0 at j
  rw [cut,(secC_center hy w).top,one_mul,sub_eq_zero] at j
  change _=cut (secV y w) i (main T _ _ _ _ _ _ _ _ _)
  rw [secRsub,coeff_sub,coeff_C_mul,j]
  exact congrArg (cut (secV y w) i) t

def actual (y : K[X]) (w : RowInput K) (z l k d : K) (i : Fin 7) :=
  let T := sectionT y w
  term (y.coeff 30) (y.coeff 29) T (secV y w) (secW y w) (lOf y T)
    (pOf y T) (y%ₘT) w.s w.r z l k d i

theorem evaluation (hy : Centered y 32) (w : RowInput K) (nz : z≠0) (nl : l≠0)
    (c : K) (e : k*c*z*l^2=d) (i : Fin 7) :
    actual y w z l k d i=k*(z*l)^exponent i*row y (sample w z l c) (bottom i).val := by
  let T := sectionT y w
  let V := secV y w
  let W := secW y w
  let L := lOf y T
  let P := pOf y T
  let O := y%ₘT
  let u := sample w z l c
  have ok : SectionOK y w T := sectionT_ok hy w
  have hv : Centered V 8 := v_top hy ok.cent
  have hw : Centered W 4 := w_top hy ok.cent
  have hl : L.natDegree≤6 := degree_drop_of_coeff
    (Nat.le_of_lt_succ (show L.natDegree<8 from l_bound hy ok.cent)) ok.L7 (by decide)
  have top (j : ℕ) (hj : j=11 ∨ j=10 ∨ j=9 ∨ j=7) :
      quad T V W L P O w.s w.r z l k d j=k*(z*l)^2*(secRsub y u).coeff j := by
    rw [project_original hy u j (by omega)]
    exact (scale_quad hv hw hl nz nl T P O w.s w.r k d c e j hj).symm
  have last (j : ℕ) (hj : j=6 ∨ j=5 ∨ j=3) :
      third T V W L P O w.s w.r z l k d j=k*(z*l)^3*(secRsub y u).coeff j := by
    rw [project_original hy u j (by omega)]
    exact (scale hv hw nz nl T L P O w.s w.r k d c e j (by omega)).symm

  let a := quad T V W L P O w.s w.r z l k d
  let b := third T V W L P O w.s w.r z l k d
  fin_cases i
  · exact top 11 (by decide)
  · exact top 10 (by decide)
  · exact top 9 (by decide)
  · change a 7-algebraMap ℚ K (1/4)*(y.coeff 29*a 10+y.coeff 30*a 9)=
      k*(z*l)^2*((secRsub y u).coeff 7-algebraMap ℚ K (1/4)*
        (y.coeff 29*(secRsub y u).coeff 10+y.coeff 30*(secRsub y u).coeff 9))
    dsimp only [a]
    rw [top 7 (by decide),top 10 (by decide),top 9 (by decide)]
    ring
  · exact last 6 (by decide)
  · exact last 5 (by decide)
  change b 3-algebraMap ℚ K (1/8)*(y.coeff 29*b 6+y.coeff 30*b 5)=
    k*(z*l)^3*((secRsub y u).coeff 3-algebraMap ℚ K (1/8)*
      (y.coeff 29*(secRsub y u).coeff 6+y.coeff 30*(secRsub y u).coeff 5))
  dsimp only [b]
  rw [last 3 (by decide),last 6 (by decide),last 5 (by decide)]
  ring

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] {v : Valuation K Γ}

theorem actual_zero (m : Model v y w) (hz : z*l*w.t=1) (e : k*w.c*z*l^2=d)
    (i : Fin 7) : actual y {w with s:=z*w.s,r:=z*w.r} z l k d i=0 := by
  have p := left_ne_zero_of_mul_eq_one hz
  have nz := left_ne_zero_of_mul p
  have nl := right_ne_zero_of_mul p
  have u : sample {w with s:=z*w.s,r:=z*w.r} z l w.c=Jet.atU w 0 := by
    simp only [sample,Jet.atU,inv_eq_of_mul_eq_one_right hz,mul_div_cancel_left₀ _ nz]
  rw [evaluation m.center _ nz nl _ e,u]
  have h := stable m (bottom i) (Or.inr (by simp [bottom]))
  change _*rowU y w 0 (bottom i).val=0
  rw [h,mul_zero]

#print axioms project_original
#print axioms evaluation
#print axioms actual_zero
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
