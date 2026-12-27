import FirstPeakOcticJetDepthSharpen
import FirstPeakOcticJetDepthFirst
import FirstPeakOcticJetDepthInterpolate
import FirstPeakOcticJetDepthValues
import SecondPoleLinkPeakExtraDepthRows

/-! Assemble the deep chart from the actual shifted heads. Only the three bounded divided differences need a separate choice. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Semilinear.SecondPole
variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b : K}

def state (y : K[X]) (w : RowInput K) (a b p q r : K) : DeepOctic.Chart K where
  x := w.x
  u := w.u
  h := w.t⁻¹
  δ := w.t^2/w.c
  F := w.f/a
  G := w.g/b
  S := w.s/a
  Z := w.r/b
  H := Force.valueH y w/(a*b)
  D₀ := InverseX.h0 y w/(a*b)
  D₁ := InverseX.h1 y w/(a*b)
  k4 := base y w a b 1 0+InverseX.h0 y w/(a*b)
  k5 := p
  k6 := q
  k7 := r
  k8 := base y w a b w.t⁻¹ 4
  k9 := base y w a b w.t⁻¹ 5
  k10 := base y w a b w.t⁻¹ 6
  y6 := Slots.shift6 y w a
  y7 := shift7 y w
  c8 := lift y w a b 4
  c9 := lift y w a b 5
  c10 := lift y w a b 6
  a0 := (sixth y w a).c0
  a1 := (sixth y w a).c1
  a2 := (sixth y w a).c2
  a3 := (sixth y w a).c3
  b0 := (thirdLine y w a b).c0
  b1 := (thirdLine y w a b).c1
  b2 := (thirdLine y w a b).c2
  b3 := (thirdLine y w a b).c3

theorem scales (y : K[X]) (w : RowInput K) (p q r : K) (na : a≠0) (nb : b≠0) :
    let W := state y w a b p q r
    W.e=η y w/(a*b) ∧ W.J=core y w a b/(a*b) ∧
      W.M=(core y w a b-η y w/2)/(a*b) := by
  have d : mix w a b/(a*b)=w.f/a+w.g/b := by unfold mix;field_simp;ring
  have m : core y w a b/(a*b)=InverseX.h1 y w/(a*b)+3*(w.f/a+w.g/b) := by
    rw [core,add_div,mul_div_assoc,d]
  dsimp only [DeepOctic.Chart.M,DeepOctic.Chart.e,DeepOctic.Chart.J,state,η]
  rw [sub_div,m]
  exact ⟨by ring,rfl,by ring⟩

variable {A : ValuationSubring K} {ρ x : K}
structure Slopes (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (a b p q r : K) : Prop where
  p0 : A.valuation p≤1
  q0 : A.valuation q≤1
  r0 : A.valuation r≤1
  p1 : base y w a b w.t⁻¹ 1=base y w a b 0 1+w.t⁻¹*p
  q1 : base y w a b w.t⁻¹ 2=base y w a b 0 2+w.t⁻¹*q
  r1 : base y w a b w.t⁻¹ 3=base y w a b 0 3+w.t⁻¹*r

theorem Data.slopes [Algebra PencilField K] [CharZero (ResidueField A)]
    (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation) :
    ∃ p q r, Slopes A y w a b p q r := by
  have v := D.divide_main hc D.inv.1.le (k:=1) (d:=0) (map_one _).le
    (by rw [map_zero];exact zero_le)
  obtain ⟨p,p0,p1⟩ := v 1
  obtain ⟨q,q0,q1⟩ := v 2
  obtain ⟨r,r0,r1⟩ := v 3
  exact ⟨p,q,r,p0,q0,r0,p1,q1,r1⟩

#print axioms state
#print axioms scales
#print axioms Data.slopes
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The original first-pencil equations imply the ten rows of the deep chart, including the full mixed shift of the seventh equation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Semilinear.SecondPole
variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b p q r : K}
    {A : ValuationSubring K} {ρ x : K}

theorem Data.equations (D : Data A y w ρ a b x) (f : Slopes A y w a b p q r) :
    DeepOctic.Rows (state y w a b p q r) := by
  have g := slots D.model.center D.even D.odd
  obtain ⟨na,nb,_,_⟩ := D.nonzero
  obtain ⟨ex,j,m⟩ := scales y w p q r na nb
  obtain ⟨lo,hi⟩ := solution D
  obtain ⟨_,y5,y6,y7⟩ := g.base_zero
  have z := g.faces na nb
  dsimp only at z
  have first (i : Fin 7) (hi : i.val<4) : lift y w a b i=0 := by
    rw [lift_eq]
    fin_cases i <;> first | rfl | norm_num at hi
  have eqn (i : Fin 7) := relation y w a b D i
  have first4 (i : Fin 7) (hi : i.val<4) :
      w.t^2/w.c*base y w a b w.t⁻¹ i+face y w a b i=0 := by
    have t := eqn i
    rw [first i hi,mul_zero,add_zero] at t
    exact t
  constructor
  · have t := InverseX.quadratic D.model.center w
    have h : (secS y w).coeff 7=0 := congrFun D.model.solve 0
    rw [h,mul_zero] at t
    rw [ex]
    dsimp only [state,η]
    linear_combination (-1/(6*(a*b)))*t
  · exact lo
  · rw [m]
    exact hi
  · have t := first4 0 (by decide)
    rw [z,g.first_base] at t
    rw [ex]
    change w.t^2/w.c*(w.t⁻¹^2*(base y w a b 1 0+InverseX.h0 y w/(a*b))-
      w.t⁻¹*(InverseX.h0 y w/(a*b)))-η y w/(a*b)/3=0
    change w.t^2/w.c*(w.t⁻¹^2*(base y w a b 1 0+InverseX.h0 y w/(a*b))-
      w.t⁻¹*(InverseX.h0 y w/(a*b)))+ -(η y w/(a*b))/3=0 at t
    linear_combination t
  · have t := first4 1 (by decide)
    rw [z,f.p1,y5] at t
    change w.t^2/w.c*(-w.f/a+w.t⁻¹*p)+2*(w.s/a)=0 at t
    dsimp only [state]
    linear_combination t
  · have t := first4 2 (by decide)
    rw [z,f.q1,y6] at t
    change w.t^2/w.c*(-w.g/b+w.t⁻¹*q)+
      (2*(w.r/b)+Slots.shift6 y w a*(η y w/(a*b)))=0 at t
    rw [ex]
    dsimp only [state]
    linear_combination t
  · have t := first4 3 (by decide)
    rw [z,f.r1,y7] at t
    change w.t^2/w.c*((-InverseX.h1 y w-6*mix w a b+η y w/2)/(a*b)+w.t⁻¹*r)+
      (-InverseX.h0 y w/(a*b)-4*(w.s/a+w.r/b)+shift7 y w*(η y w/(a*b)))=0 at t
    have d : mix w a b/(a*b)=w.f/a+w.g/b := by unfold mix;field_simp;ring
    rw [ex]
    dsimp only [state]
    linear_combination t + (6*(w.t^2/w.c))*d
  · have t := eqn 4
    rw [z] at t
    change w.t^2/w.c*base y w a b w.t⁻¹ 4+ -2*(w.f/a)+w.t⁻¹*lift y w a b 4=0 at t
    dsimp only [state]
    linear_combination t
  · have t := eqn 5
    rw [z] at t
    change w.t^2/w.c*base y w a b w.t⁻¹ 5+ -2*(w.g/b)+w.t⁻¹*lift y w a b 5=0 at t
    dsimp only [state]
    linear_combination t
  have t := eqn 6
  rw [z] at t
  change w.t^2/w.c*base y w a b w.t⁻¹ 6+
    (-2*(core y w a b/(a*b))+2*(η y w/(a*b))/3)+w.t⁻¹*lift y w a b 6=0 at t
  rw [ex,j]
  dsimp only [state]
  linear_combination t

#print axioms Data.equations
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! All numerical bounds and the strict comparison in the deep chart are inherited from the original valuation. The control on each derivative is recorded before any cancellation. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

open Semilinear.SecondPole
variable {K : Type} [Field K] [CharZero K] {y : K[X]} {w : RowInput K} {a b p q r : K}
    {A : ValuationSubring K} {ρ x : K}

theorem Data.gap (D : Data A y w ρ a b x) (p q r : K)
    (g : A.valuation (InverseX.h0 y w-2*InverseX.h1 y w-Force.valueH y w-2*w.f*w.g/3)<
      A.valuation (InverseX.h1 y w+Force.valueH y w)) :
    DeepOctic.Gap A.valuation (state y w a b p q r) := by
  obtain ⟨na,nb,_,_⟩ := D.nonzero
  have t := div_lt_div_of_pos_right g (A.valuation.pos_iff.mpr (mul_ne_zero na nb))
  rw [←map_div₀,←map_div₀] at t
  have u : InverseX.h0 y w/(a*b)-2*(InverseX.h1 y w/(a*b))-Force.valueH y w/(a*b)-
      2*(w.f/a)*(w.g/b)/3=
      (InverseX.h0 y w-2*InverseX.h1 y w-Force.valueH y w-2*w.f*w.g/3)/(a*b) := by
    field_simp
    ring
  dsimp only [DeepOctic.Gap,state]
  rw [u,←add_div]
  exact t

variable [Algebra PencilField K] [CharZero (ResidueField A)]

theorem Data.estimates (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation)
    (f : Slopes A y w a b p q r) :
    DeepOctic.Bounds A.valuation (state y w a b p q r) := by
  let v := A.valuation
  obtain ⟨_,_,nt,nc⟩ := D.nonzero
  have m : v (Force.valueH y w/(a*b))<1 := by
    rw [map_div₀,map_mul,div_lt_one₀ (mul_pos D.basis.sizes.up D.basis.sizes.vp)]
    exact (far_sizes D.basis D.bound D.far).2.2.2
  obtain ⟨l,⟨a0,a1,a2,a3⟩,b0,b1,b2,b3⟩ := D.cubics hc
  have k : v (base y w a b 1 0+InverseX.h0 y w/(a*b))≤1 :=
    v.map_add_le (D.read_main hc (z:=1) (k:=1) (d:=0) (map_one _).le
      (map_one _).le (by rw [map_zero];exact zero_le) 0).1 l.le
  obtain ⟨k8,k9,k10,c8,c9,c10⟩ := D.last hc
  obtain ⟨y6,y7,l8,l10⟩ := D.sharpen hc
  have t := (scales y w p q r D.nonzero.1 D.nonzero.2.1).1
  refine ⟨hc.integer_unit,D.inv.1,D.inv.2,inv_ne_zero nt,
    div_ne_zero (pow_ne_zero 2 nt) nc,m,l,k,f.p0,f.q0,f.r0,y6,y7,
    ?_,?_,?_,?_,?_,?_,a0,a1,a2,a3,b0,b1,b2,b3,?_,?_⟩
  · have h := reads_difference (p:= -8) k8 (by rw [map_neg,map_ofNat])
    rw [map_neg,map_ofNat] at h
    exact h
  · have h := reads_difference (p:= -8) k9 (by rw [map_neg,map_ofNat])
    rw [map_neg,map_ofNat] at h
    exact h
  · have h := reads_difference (p:= -48) k10 (by rw [map_neg,map_ofNat])
    rw [map_neg,map_ofNat] at h
    exact h
  · have h := reads_difference (p:=40) c8 (by rw [map_ofNat])
    rw [map_ofNat] at h
    exact h
  · have h := reads_difference (p:=40) c9 (by rw [map_ofNat])
    rw [map_ofNat] at h
    exact h
  · have h := reads_difference (p:= -400) c10 (by rw [map_neg,map_ofNat])
    rw [map_neg,map_ofNat] at h
    exact h
  · rw [t]
    exact l8
  rw [t]
  exact l10

#print axioms Data.gap
#print axioms Data.estimates
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
