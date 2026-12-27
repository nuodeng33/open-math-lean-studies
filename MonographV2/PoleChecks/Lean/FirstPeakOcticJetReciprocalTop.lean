import FirstPeakOcticJetReciprocalEstimates
import FirstPeakOcticJetOrientation
import SecondOriginalHighQuadratic

/-! The exact rescaled half-difference. Two integral evaluations of the seventh slot control the product xH without dividing by H. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace InverseX
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates

variable {K : Type} [Field K] [CharZero K]
def base (w : RowInput K) (i : K) := {w with x:=i,t:=0,c:=0,u:=0}
def high (y : K[X]) (w : RowInput K) (i : K) := (secS y (base w i)).coeff 7
def lead (y : K[X]) (w : RowInput K) (i : K) := Paired.h0 (principal (bare y (base w i)))
def column (p : Paired.Point K) := 20*p.b^3*p.P+p.b*p.Q+20*p.a^3*p.L
def combo (y : K[X]) (w : RowInput K) := column (principal (bare y w))
def η (y : K[X]) (w : RowInput K) := w.x*Force.valueH y w
def h0 (y : K[X]) (w : RowInput K) := (pOf y (sectionT y (base w 0))).coeff 7
def h1 (y : K[X]) (w : RowInput K) :=
  let t := sectionT y (base w 0)
  (lOf y t).coeff 3-(wOf y t).coeff 2*w.g-(wOf y t).coeff 1*w.f

variable {y : K[X]} {w : RowInput K}

theorem quadratic (hy : Centered y 32) (w : RowInput K) :
    6*(secS y w).coeff 7=6*h0 y w+6*w.x*h1 y w-Force.valueH y w*w.x^2 := by
  have m := (actual_second_high_quadratic hy w).1
  have h : 120*w.a*w.b-45*(w.a*y.coeff 29+w.b*y.coeff 30)+
      16*y.coeff 30*y.coeff 29+y.coeff 27=Force.valueH y w := by
    unfold Force.valueH Force.signal Force.oddHead Force.evenHead
    ring
  rw [h] at m
  exact m

theorem evaluate (hy : Centered y 32) (w : RowInput K) (j : K) :
    6*high y w j=6*h0 y w+6*j*h1 y w-Force.valueH y w*j^2 :=
  quadratic hy (base w j)

theorem identity (hy : Centered y 32) (hx : w.x≠0) (p : (secS y w).coeff 7=0) :
    η y w=6*high y w 1-6*high y w 0+Force.valueH y w+6*w.x⁻¹*high y w 0 := by
  have a := quadratic hy w
  rw [p,mul_zero] at a
  have b := evaluate hy w 1
  have c := evaluate hy w 0
  apply mul_left_cancel₀ hx
  rw [mul_add w.x _ (6*w.x⁻¹*high y w 0),
    show w.x*(6*w.x⁻¹*high y w 0)=6*high y w 0 by field_simp]
  unfold η
  linear_combination a-w.x*b+(w.x-1)*c

theorem leading_difference (y : K[X]) (w : RowInput K) :
    6*lead y w 1-6*lead y w 0+Force.valueH y w=
      -6*Force.valueH y w-6*combo y w := by
  simp only [lead,Paired.h0,principal,bare,base,Force.valueH,Force.evenHead,
    Force.oddHead,combo,column]
  ring

variable [Algebra PencilField K] {A : ValuationSubring K}
    {ρ a b : K} (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (z : Basis A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1)
include hc z hy hd in
theorem high_gap (j : K) (hj : A.valuation j≤1) :
    A.valuation (high y w j-lead y w j)<A.valuation a*A.valuation b := by
  have zj : Basis A y (base w j) ρ a b := ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have zer : A.valuation 0≤1 := by rw [map_zero];exact zero_le
  have h := moved_estimate hc zj ⟨hj,zer,zer,zer⟩ 0
    (by rw [add_zero,z.powers.lower];exact z.sizes.signal) hy hd
  rw [show moved y 0=y by simp [moved]] at h
  exact h.e0

include hc source z in
theorem lead_bound (j : K) (hj : A.valuation j≤1) :
    A.valuation (lead y w j)≤A.valuation a*A.valuation b := by
  let v := A.valuation
  let t := principal (bare y (base w j))
  have zj : Basis A y (base w j) ρ a b := ⟨z.powers,z.sizes,z.ea,z.eb,z.ef,z.eg,z.es,z.er⟩
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have fit := chart_bounds hc source zj ⟨hj,zer,zer,zer⟩
  have l := Paired.link0 A.subtype (integralPoint _ fit)
  rw [up] at l
  have e := (A.valuation_le_one_iff _).mpr (Paired.rep0 (integralPoint _ fit)).property
  change v (A.subtype (Paired.rep0 (integralPoint _ fit)))≤1 at e
  have n : v (54:K)=1 := by simpa using hc.integer_unit 54 (by decide)
  rw [l,map_mul,n,one_mul] at e
  change v (Paired.h0 t)≤_
  rw [Paired.restore0 t (v.pos_iff.mp z.sizes.up) (v.pos_iff.mp z.sizes.vp),
    map_mul,map_mul]
  exact mul_le_of_le_one_right zero_le e

include hc source z hy hd in
theorem transport (pole : 1<A.valuation w.x) (p : (secS y w).coeff 7=0) :
    let v := A.valuation
    v (η y w)≤v a*v b ∧ v (Force.valueH y w)<v a*v b ∧
      v (η y w+6*combo y w)<v a*v b := by
  intro v
  let D := v a*v b
  have pos : 0<D := mul_pos z.sizes.up z.sizes.vp
  have c6 : v 6=1 := by simpa using hc.integer_unit 6 (by decide)
  have c120 : v 120=1 := by simpa using hc.integer_unit 120 (by decide)
  have times {s : K} (e : v s≤D) : v (6*s)≤D := by rw [map_mul,c6,one_mul];exact e
  have less {s : K} (e : v s<D) : v (6*s)<D := by rw [map_mul,c6,one_mul];exact e
  have h : v (Force.valueH y w)≤D := by
    unfold Force.valueH
    apply v.map_add_le
    · rw [map_mul,map_mul,c120,one_mul]
      exact mul_le_mul z.ea z.eb zero_le zero_le
    rw [z.powers.lower]
    exact z.sizes.signal
  have lim (i : K) (u : v i≤1) : v (high y w i)≤D := by
    have hl := lead_bound hc source z i u
    have e := v.map_add_le (high_gap hc z hy hd i u).le hl
    rw [sub_add_cancel] at e
    exact e
  have l0 : v 0≤1 := by rw [map_zero];exact zero_le
  have l1 : v 1≤1 := (map_one _).le
  have t : v w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ pole
  have nz := v.pos_iff.mp (zero_lt_one.trans pole)
  have inv {u : K} (l : v u≤D) : v (w.x⁻¹*u)<D := by
    rw [map_mul]
    exact (mul_le_mul_of_nonneg_left l zero_le).trans_lt (mul_lt_of_lt_one_left pos t)
  have tail : v (6*w.x⁻¹*high y w 0)<D := by
    rw [mul_assoc];exact less (inv (lim 0 l0))
  have eq := identity hy nz p
  have e : v (η y w)≤D := by
    rw [eq]
    exact v.map_add_le (v.map_add_le (v.map_sub_le (times (lim 1 l1))
      (times (lim 0 l0))) h) tail.le
  have k : v (Force.valueH y w)<D := by
    have r := inv e
    rw [η,inv_mul_cancel_left₀ nz] at r
    exact r
  refine ⟨e,k,?_⟩
  rw [show η y w+6*combo y w =
    (6*(high y w 1-lead y w 1)-6*(high y w 0-lead y w 0))-
      6*Force.valueH y w+6*w.x⁻¹*high y w 0 by
        linear_combination eq+leading_difference y w]
  exact v.map_add_lt (v.map_sub_lt (v.map_sub_lt (less (high_gap hc z hy hd 1 l1))
    (less (high_gap hc z hy hd 0 l0))) (less k)) tail

#print axioms quadratic
#print axioms identity
#print axioms leading_difference
#print axioms high_gap
#print axioms lead_bound
#print axioms transport
end InverseX
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
