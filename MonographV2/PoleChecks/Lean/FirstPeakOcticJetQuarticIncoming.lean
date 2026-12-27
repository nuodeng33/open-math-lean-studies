import FirstPeakOcticJetQuarticUnit
import FirstPeakOcticJetReciprocalLimit
import FirstPeakOcticPairedRoofEnd

/-! Specialize the low equations in the residue field at the true reciprocal parameters. Both coordinates may be small. The argument keeps the original coefficient xH even when x cannot be reduced. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] {A : ValuationSubring K}
    {y : K[X]} {w : RowInput K} {z l k d ρ a b : K}

def view (y : K[X]) (w : RowInput K) (a b x : K) :=
  anchor y {w with x:=x} a b

theorem reduce_rows {q : Point K} {J : K}
    (g : Integral A q) (hz : A.valuation z≤1) (hl : A.valuation l≤1)
    (hk : A.valuation k≤1) (hd : A.valuation d≤1) (hj : A.valuation J≤1)
    (h : ∀ i, A.valuation (roof q z l k d J i)<1) :
    FaceRows (reduce A q) (red A z) (red A l) (red A k) (red A d) (red A J) := by
  intro i
  let Z := liftTo A z hz
  let L := liftTo A l hl
  let B := liftTo A k hk
  let D := liftTo A d hd
  let S := liftTo A J hj
  have a0 : residue A (roof (integralPoint q g) Z L B D S i)=0 := by
    rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
    change A.valuation (A.subtype _)<1
    rw [roof_map,up]
    exact h i
  rw [roof_map,down,←red_of,←red_of,←red_of,←red_of,←red_of] at a0
  exact a0

variable [CharZero K] [Algebra PencilField K]
theorem specialize (hc : CenteredAtZero A.valuation) (m : Model A.valuation y w)
    (f : Basis A y (shifted w z) ρ a b) (p : w.d=1)
    (hz : A.valuation z≤1) (hl : A.valuation l≤1) (hk : A.valuation k≤1)
    (hd : A.valuation d≤1) (e : k*w.c*z*l^2=d) (t : z*l*w.t=1)
    (jh : A.valuation (η y w)≤A.valuation a*A.valuation b)
    (x : K) (g : Integral A (view y (shifted w z) a b x)) :
    FaceRows (reduce A (view y (shifted w z) a b x))
      (red A z) (red A l) (red A k) (red A d) (red A (η y w/(a*b))) := by
  have bound : A.valuation (η y w/(a*b))≤1 := by
    rw [map_div₀,map_mul,div_le_one₀ (mul_pos f.sizes.up f.sizes.vp)]
    exact jh
  apply reduce_rows g hz hl hk hd bound
  intro i
  have j := all_reference hc f m.center p jh hz hl hk hd i
  have h : actual y (shifted w z) z l k d i=0 := actual_zero m t e i
  rw [reference,h,mul_zero,zero_div,zero_sub,A.valuation.map_neg] at j
  have q : roof (view y (shifted w z) a b x) z l k d (η y w/(a*b)) i=
      roof (anchor y (shifted w z) a b) z l k d (η y w/(a*b)) i := by
    fin_cases i <;> rfl
  rw [q]
  exact j

#print axioms reduce_rows
#print axioms specialize
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! A finite representative of the half-difference together with the actual residue of xH. A pole is allowed, but only if both the linear lift and the quadratic coefficient have the prescribed limiting values. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace QuarticPole
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired

open InverseX (η)
variable {K : Type} [Field K] {A : ValuationSubring K}
    {q : Point K} {y : K[X]} {w : RowInput K} {ρ a b : K}

theorem regular_signal (g : Integral A q) :
    A.valuation (q.x*(120*q.a*q.b+q.n))≤1 ∧
      red A (q.x*(120*q.a*q.b+q.n))=
        (reduce A q).x*(120*(reduce A q).a*(reduce A q).b+(reduce A q).n) := by
  let p := integralPoint q g
  let z := p.x*(120*p.a*p.b+p.n)
  have h : A.subtype z=q.x*(120*q.a*q.b+q.n) := by
    simp only [z,map_mul,map_ofNat,map_add];rfl
  have hz : red A (A.subtype z)=residue A z := red_of z
  rw [←h,hz,←down q g]
  refine ⟨(A.valuation_le_one_iff _).mpr z.property,?_⟩
  simp only [z,p,map_add,map_mul,map_ofNat,Paired.move]

structure Incoming (A : ValuationSubring K) (y : K[X]) (w : RowInput K) (a b x : K) : Prop where
  representative : A.valuation w.x≤1 → x=w.x
  fit : Integral A (view y w a b x)
  axes : Oriented (reduce A (view y w a b x))
  bound : A.valuation (η y w)≤A.valuation a*A.valuation b
  equation : Incident (reduce A (view y w a b x)) (red A (η y w/(a*b)))

variable [CharZero K] [Algebra PencilField K]
    (hc : CenteredAtZero A.valuation)
    (source : ∀ i : Fin 31, y.coeff i.val=ρ^(32-i.val)*target K dst₁ i)
    (p : Force.Powers A y ρ) (e : Selected A y w ρ a b)
    (hy : Centered y 32) (hd : w.d=1) (sol : (secS y w).coeff 7=0)

include hc source p e hy hd sol
theorem incoming :
    ∃ x, Incoming A y w a b x ∧
      (120*(reduce A (view y w a b x)).a*(reduce A (view y w a b x)).b+
        (reduce A (view y w a b x)).n≠0 → A.valuation w.x≤1) := by
  let _ : CharZero (ResidueField A) := residual_charZero hc
  let v := A.valuation
  have f := selected_basis e p
  have un := v.pos_iff.mp f.sizes.up
  have vn := v.pos_iff.mp f.sizes.vp
  have pos := mul_pos f.sizes.up f.sizes.vp
  have zer : v 0≤1 := by rw [map_zero];exact zero_le
  have fb (x : K) : Basis A y (InverseX.base w x) ρ a b :=
    ⟨f.powers,f.sizes,f.ea,f.eb,f.ef,f.eg,f.es,f.er⟩
  have se (x : K) : Selected A y (InverseX.base w x) ρ a b := e
  have ft (x : K) (h : v x≤1) : Free A (InverseX.base w x) := ⟨h,zer,zer,zer⟩
  rcases le_or_gt (v w.x) 1 with hx|hx
  · let q := view y w a b w.x
    have fit : Integral A q := chart_bounds hc source (fb w.x) (ft w.x hx)
    have sig := regular_signal fit
    have iden : η y w/(a*b)=q.x*(120*q.a*q.b+q.n) := quotient y w a b
    rw [←iden] at sig
    refine ⟨w.x,⟨fun _ => rfl,fit,active hc source p (se w.x) (ft w.x hx),?_,
      .inl ⟨sig.2,?_⟩⟩,fun _ => hx⟩
    · have b0 := sig.1
      rw [map_div₀,map_mul,div_le_one₀ pos] at b0
      exact b0
    have h : InverseX.high y w w.x=0 := by
      rw [InverseX.high,high_eq_seven hy]
      rw [high_eq_seven hy] at sol
      exact sol
    have t := PoleC.sample_error hc (fb w.x) hy hd hx zer zer zer 0
    change v (InverseX.high y w w.x/Paired.factor a b 0-h0 q)<1 at t
    rw [h,zero_div,zero_sub,v.map_neg] at t
    have a0 := link0 A.subtype (integralPoint q fit)
    rw [up] at a0
    have z0 : residue A (rep0 (integralPoint q fit))=0 := by
      rw [residue_eq_zero_iff,A.valuation_lt_one_iff]
      change v (A.subtype (rep0 (integralPoint q fit)))<1
      rw [a0,map_mul,show v 54=1 by simpa only [Nat.cast_ofNat] using hc.integer_unit 54 (by decide),one_mul]
      exact t
    have h0 : residue A (wall (integralPoint q fit) 0)=0 := z0
    rw [wall_map,down] at h0
    exact h0
  let q := view y w a b 0
  have fit : Integral A q := chart_bounds hc source (fb 0) (ft 0 zer)
  obtain ⟨j,l,c⟩ := InverseX.transport hc source f hy hd hx sol
  have zn : 120*(reduce A q).a*(reduce A q).b+(reduce A q).n=0 := by
    apply InverseX.mixed_head fit
    change v (120*(InverseX.point y w a b).a*(InverseX.point y w a b).b+
      (InverseX.point y w a b).n)<1
    rw [InverseX.head_identity,map_div₀,map_mul,div_lt_one₀ pos]
    exact l
  refine ⟨0,⟨fun h => False.elim (hx.not_ge h),fit,active hc source p (se 0) (ft 0 zer),
    j,.inr ⟨zn,?_⟩⟩,fun t => False.elim (t zn)⟩
  have small : v (η y w/(a*b))≤1 := by rw [map_div₀,map_mul,div_le_one₀ pos];exact j
  apply InverseX.mixed_column fit small
  change v (η y w/(a*b)+6*InverseX.residueColumn (InverseX.point y w a b))<1
  rw [InverseX.column_identity y w un vn,map_div₀,map_mul,div_lt_one₀ pos]
  exact c

#print axioms regular_signal
#print axioms incoming
end QuarticPole
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
