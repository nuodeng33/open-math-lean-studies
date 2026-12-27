import FirstPeakOcticJetQuarticExact
import FirstPeakOcticJetReciprocalPolynomial
import FirstPeakOcticJetVerticalRegularHigh

/-! A two-stage interpolation valid for arbitrary choices of the homogeneous displacement pair. All division and row adjustment takes place before either reciprocal parameter is specialized. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

variable {K : Type} [Field K] [CharZero K]

def reference (y : K[X]) (w : RowInput K) (q : Point K) (J B z l k d : K) (i : Fin 7) :=
  54*actual y w z l k d i/B-roof q z l k d J i

def polynomial (y : K[X]) (w : RowInput K) (q : Point K) (J B k d : K)
    (z l : K[X]) (i : Fin 7) : K[X] :=
  let T := sectionT y w
  C (54/B)*term (C (y.coeff 30)) (C (y.coeff 29)) (T.map C) ((secV y w).map C)
    ((secW y w).map C) ((lOf y T).map C) ((pOf y T).map C) ((y%ₘT).map C)
    (C w.s) (C w.r) z l (C k) (C d) i-
      roof (InverseX.extendPoint q) z l (C k) (C d) (C J) i

theorem sample_poly (y : K[X]) (w : RowInput K) (q : Point K)
    (J B k d : K) (z l : K[X]) (i : Fin 7) (u : K) :
    (polynomial y w q J B k d z l i).eval u=
      reference y w q J B (z.eval u) (l.eval u) k d i := by
  let f := evalRingHom u
  let g := rat f
  let T := sectionT y w
  have e (x : K) : f (C x)=x := eval_C
  have eq : f.comp C=RingHom.id K := RingHom.ext fun x => e x
  have s (p : K[X]) : (p.map C).map f=p := by rw [map_map,eq,map_id]
  have t := term_map g (C (y.coeff 30)) (C (y.coeff 29)) (T.map C) ((secV y w).map C)
    ((secW y w).map C) ((lOf y T).map C) ((pOf y T).map C) ((y%ₘT).map C)
    (C w.s) (C w.r) z l (C k) (C d) i
  have b : move f (InverseX.extendPoint q)=q := by simp only [Paired.move,InverseX.extendPoint,e]
  have r : g.toRingHom=f := rfl
  have r' (p : K[X]) : g p=f p := rfl
  simp only [r,r',s,e] at t
  change f (polynomial y w q J B k d z l i)=_
  unfold polynomial
  dsimp only
  rw [map_sub,map_mul,e,t,roof_map,b,e,e,e,reference,div_mul_eq_mul_div]
  rfl

variable {Γ : Type} [LinearOrderedCommGroupWithZero Γ] (v : Valuation K Γ)

theorem test_units (unit : ∀ n : ℕ, n≠0 → v (n:K)=1)
    (y : K[X]) (w : RowInput K) (q : Point K) (J B k d : K) (i : Fin 7)
    (z l : K) (hz : v z≤1) (hl : v l≤1)
    (h : ∀ x t : K, v x=1 → v t=1 → v (reference y w q J B x t k d i)<1) :
    v (reference y w q J B z l k d i)<1 := by
  have a := sampling v unit z hz (polynomial y w q J B k d X (C l) i) (b:=1)
  simp only [sample_poly,eval_X,eval_C] at a
  apply a
  intro x hx
  have b := sampling v unit l hl (polynomial y w q J B k d (C (x:K)) X i) (b:=1)
  simp only [sample_poly,eval_X,eval_C] at b
  exact b (fun j hj => h _ _ (unit x hx) (unit j hj))

#print axioms sample_poly
#print axioms test_units
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! For every integral sample of the quartic and the independent constant, the normalized gap is strictly small on the low slots. The original half-difference remains arbitrary. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (row η)
variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b : K}
    (hc : CenteredAtZero A.valuation) (f : Basis A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1)
    (jh : A.valuation (η y w)≤A.valuation a*A.valuation b)
    (ht : A.valuation w.t≤1) (hu : w.u=0) (h0 : A.valuation w.c≤1)

include hc f hy hd jh ht hu h0
theorem low_gap (i : Fin 11) (hi : 4≤ i.val) :
    A.valuation (InverseX.delta y w i)<InverseX.size (A.valuation a) (A.valuation b) i := by
  let v := A.valuation
  have n : i≠0 := by omega
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  rcases le_or_gt (v w.x) 1 with hx|hx
  · have u : v w.u≤1 := by rw [hu];exact zer
    have e := InverseX.moved_estimate hc f ⟨hx,ht,u,h0⟩ 0
      (by rw [add_zero,f.powers.lower];exact f.sizes.signal) hy hd
    rw [show InverseX.moved y 0=y by simp [InverseX.moved]] at e
    exact InverseX.small e _ n
  have nx := v.pos_iff.mp (zero_lt_one.trans hx)
  have bnd : v w.x⁻¹<1 := by rw [map_inv₀];exact inv_lt_one_of_one_lt₀ hx
  have e := InverseX.transfer hc f hy hd ht h0 jh zer bnd.le i n
  have m : InverseX.vary w w.x⁻¹ 0=w := by
    simp only [InverseX.vary,inv_inv,zero_mul]
    rw [←hu]
  rw [←InverseX.eval_gap hy,InverseX.gap_value hy _ _ _ (inv_ne_zero nx) _ n,
    InverseX.at_target _ _ nx,m,ite_eq_right (by omega),mul_one,map_mul,
    show v 54=1 by simpa using hc.integer_unit 54 (by decide),one_mul] at e
  exact e

theorem low_row (i : Fin 11) (hi : 4≤ i.val) :
    A.valuation (row y w i.val/Paired.factor a b i-raw (chart y w a b) i)<1 := by
  let v := A.valuation
  let q := principal (bare y w)
  have h := low_gap hc f hy hd jh ht hu h0 i hi
  have r : InverseX.terms q i=raw q i := by fin_cases i <;> first | exact absurd hi (by decide) | rfl
  have pa := v.pos_iff.mp f.sizes.up
  have pb := v.pos_iff.mp f.sizes.vp
  have np : Paired.factor a b i≠0 := by
    unfold Paired.factor
    split
    · exact pa
    split
    · exact pb
    exact mul_ne_zero pa pb
  change v (row y w i.val-InverseX.terms q i)<_ at h
  rw [r,raw_scale q pa pb,←InverseX.factor_size,
    ←div_mul_cancel₀ (row y w i.val) np,mul_comm _ (Paired.factor a b i),←mul_sub] at h
  exact InverseX.strict h

#print axioms low_gap
#print axioms low_row
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The principal transform agrees with the normalized true rows up to a strict error on the two-dimensional unit chart. The two coordinates for the constant enter homogeneously. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (row η)
variable {K : Type} [Field K] [CharZero K]
    {A : ValuationSubring K} {y : K[X]} {w : RowInput K} {ρ a b z l d k : K}

def anchor (y : K[X]) (w : RowInput K) (a b : K) :=
  chart y {w with u:=0,c:=0,t:=0} a b

omit [CharZero K] in
theorem sampled (y : K[X]) (w : RowInput K) (a b z l d : K) :
    chart y (sample w z l (d/(z*l^2))) a b=strain (anchor y w a b) z l d := by
  simp only [sample,anchor,chart,Paired.normalized,principal,bare,Force.evenHead,Force.oddHead,strain]
  congr 1 <;> ring

omit [CharZero K] in
theorem quotient (y : K[X]) (w : RowInput K) (a b : K) :
    let q := anchor y w a b
    η y w/(a*b)=q.x*(120*q.a*q.b+q.n) := by
  simp only [anchor,chart,Paired.normalized,principal,bare,η,Force.valueH,Force.evenHead,Force.oddHead]
  ring

variable [Algebra PencilField K]
    (hc : CenteredAtZero A.valuation) (f : Basis A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1)
    (jh : A.valuation (η y w)≤A.valuation a*A.valuation b)

include hc f hy hd jh
theorem unit_reference (hz : A.valuation z=1) (hl : A.valuation l=1)
    (dc : A.valuation d≤1) (i : Fin 7) :
    A.valuation (reference y w (anchor y w a b) (η y w/(a*b))
      (Paired.factor a b (bottom i)) z l 1 d i)<1 := by
  let v := A.valuation
  let c := d/(z*l^2)
  let W := sample w z l c
  have nz := v.ne_zero_iff.mp (hz.trans_ne one_ne_zero)
  have nl := v.ne_zero_iff.mp (hl.trans_ne one_ne_zero)
  have m : Basis A y W ρ a b := by
    refine ⟨f.powers,f.sizes,f.ea,f.eb,f.ef,f.eg,?_,?_⟩
    · change v (w.s/z)≤v a
      rw [map_div₀,hz,div_one];exact f.es
    change v (w.r/z)≤v b
    rw [map_div₀,hz,div_one];exact f.er
  have ht : v W.t≤1 := by
    change v (z*l)⁻¹≤1
    rw [map_inv₀,map_mul,hz,hl,one_mul,inv_one]
  have h0 : v W.c≤1 := by
    change v (d/(z*l^2))≤1
    rw [map_div₀,map_mul,map_pow,hz,hl,one_pow,one_mul,div_one]
    exact dc
  have e := low_row hc m hy hd jh ht rfl h0 (bottom i) (by simp [bottom])
  have w0 : 1*c*z*l^2=d := by rw [one_mul,mul_assoc,div_mul_cancel₀ _ (mul_ne_zero nz (pow_ne_zero _ nl))]
  have r : chart y W a b=strain (anchor y w a b) z l d := sampled _ _ _ _ _ _ _
  have h : v (54*(z*l)^exponent i)=1 := by
    rw [map_mul,map_pow,map_mul,hz,hl,one_mul,one_pow,mul_one]
    simpa using hc.integer_unit 54 (by decide)
  rw [reference,evaluation hy _ nz nl c w0,one_mul,quotient y w a b,roof_read _ nz nl,
    ←r,←mul_assoc,mul_div_assoc,←mul_sub,map_mul,h,one_mul]
  exact e

omit hc f hy hd jh [Algebra PencilField K] in
theorem reference_linear (y : K[X]) (w : RowInput K) (q : Point K) (J B z l k d : K) (i : Fin 7) :
    reference y w q J B z l k d i=k*reference y w q J B z l 1 0 i+
      d*(reference y w q J B z l 1 1 i-reference y w q J B z l 1 0 i) := by
  have h : actual y w z l k d i=k*actual y w z l 1 0 i+
      d*(actual y w z l 1 1 i-actual y w z l 1 0 i) := by
    fin_cases i <;> norm_num [actual,term,adjusted,bottom,family,quad,third] <;> ring
  unfold reference
  rw [roof_linear q z l k d,h]
  ring

theorem all_reference (hz : A.valuation z≤1) (hl : A.valuation l≤1)
    (kc : A.valuation k≤1) (dc : A.valuation d≤1) (i : Fin 7) :
    A.valuation (reference y w (anchor y w a b) (η y w/(a*b))
      (Paired.factor a b (bottom i)) z l k d i)<1 := by
  let v := A.valuation
  apply test_units v hc.integer_unit _ _ _ _ _ _ _ _ _ _ hz hl
  intro x t hx ht
  have u0 := unit_reference hc f hy hd jh hx ht
    (show v 0≤1 by rw [map_zero];exact zero_le) i
  have u1 := unit_reference hc f hy hd jh hx ht (map_one v).le i
  rw [reference_linear]
  apply v.map_add_lt
  · rw [map_mul];exact (mul_le_of_le_one_left zero_le kc).trans_lt u0
  rw [map_mul];exact (mul_le_of_le_one_left zero_le dc).trans_lt (v.map_sub_lt u1 u0)

#print axioms sampled
#print axioms quotient
#print axioms unit_reference
#print axioms reference_linear
#print axioms all_reference
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
