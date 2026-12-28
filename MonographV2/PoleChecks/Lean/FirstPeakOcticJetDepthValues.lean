import FirstPeakOcticJetDepthRead

/-! Split the scaled quartic and constant parameters before taking limits. The slope in the constant is affine in the reciprocal quartic, even for the corrected mixed final row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K]
    (y : K[X]) (w : RowInput K) (a b : K)

def base (l : K) (i : Fin 7) := main y w a b 1 0 l i
def face (i : Fin 7) := main y w a b 0 1 0 i
def lift (i : Fin 7) := main y w a b 0 1 1 i-face y w a b i

theorem split_main (k d z : K) (i : Fin 7) :
    main y w a b k d z i=k*base y w a b z i+d*main y w a b 0 1 z i := by
  have h : actual y w 1 z k d i=k*actual y w 1 z 1 0 i+d*actual y w 1 z 0 1 i := by
    fin_cases i <;> norm_num [actual,term,adjusted,bottom,QuarticPole.family,QuarticPole.quad,QuarticPole.third] <;> ring
  rw [base,main,main,main,h]
  ring

omit [CharZero K] in
theorem slope_linear (V L P : K[X]) (z s r : K) (i : ℕ) :
    project V i (Wide.slope V L P z 1 (z*s) (z*r))=
      project V i (Wide.slope V L P 0 1 (0*s) (0*r))+
        z*(project V i (Wide.slope V L P 1 1 (1*s) (1*r))-
          project V i (Wide.slope V L P 0 1 (0*s) (0*r))) := by
  have e : Wide.slope V L P z 1 (z*s) (z*r)=
      Wide.slope V L P 0 1 (0*s) (0*r)+
        C z*(Wide.slope V L P 1 1 (1*s) (1*r)-Wide.slope V L P 0 1 (0*s) (0*r)) := by
    simp only [Wide.slope,Wide.B,map_mul,map_zero,map_one]
    ring
  rw [e]
  simp only [project,coeff_add,coeff_sub,coeff_C_mul]
  ring

theorem affine (z : K) (i : Fin 7) :
    main y w a b 0 1 z i=face y w a b i+z*lift y w a b i := by
  have h : actual y w 1 z 0 1 i=actual y w 1 0 0 1 i+
      z*(actual y w 1 1 0 1 i-actual y w 1 0 0 1 i) := by
    fin_cases i <;> norm_num [actual,term,adjusted,bottom,QuarticPole.family,QuarticPole.quad,QuarticPole.third]
    all_goals
      have e (i : ℕ) := slope_linear (secV y w) (lOf y (sectionT y w))
        (pOf y (sectionT y w)) z w.s w.r i
      simp only [one_mul,zero_mul] at e
      first | ring1 | simp only [e]
    all_goals ring
  rw [lift,face,main,main,main,h]
  ring

theorem relation {A : ValuationSubring K} {ρ x : K} (h : Data A y w ρ a b x) (i : Fin 7) :
    (w.t^2/w.c)*base y w a b w.t⁻¹ i+face y w a b i+w.t⁻¹*lift y w a b i=0 := by
  have e := h.exact_main i
  rw [split_main,affine,one_mul,←add_assoc] at e
  exact e

#print axioms split_main
#print axioms slope_linear
#print axioms affine
#print axioms relation
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet

/-! The three last leading coefficients and the three constant-column intercepts. These six limits are simultaneous, with no hypothesis on the quotient parameter. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
open Polynomial OrderedB BRowBridge MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 15500000
set_option maxRecDepth 62000

namespace Depth
open Tail Semilinear StagesB MF25.BGenericSquare IsLocalRing Residual Rates
open Residual.Paired QuarticPole
open InverseX (h0 h1 η)

variable {K : Type} [Field K] [CharZero K] [Algebra PencilField K]
    {A : ValuationSubring K} [CharZero (ResidueField A)]
    {y : K[X]} {w : RowInput K} {ρ a b x : K}
namespace Data
variable (D : Data A y w ρ a b x) (hc : CenteredAtZero A.valuation)
include D hc

theorem last :
    reads A (base y w a b w.t⁻¹ 4) (-8) ∧
    reads A (base y w a b w.t⁻¹ 5) (-8) ∧
    reads A (base y w a b w.t⁻¹ 6) (-48) ∧
    reads A (lift y w a b 4) 40 ∧
    reads A (lift y w a b 5) 40 ∧
    reads A (lift y w a b 6) (-400) := by
  let q := view y w a b x
  let t := reduce A q
  have ua : t.a=1 := by change red A q.a=1;rw [show q.a=1 from D.units.1,red_one]
  have ub : t.b=1 := by change red A q.b=1;rw [show q.b=1 from D.units.2,red_one]
  have z : FarLimit t (red A (η y w/(a*b))) := D.far
  obtain ⟨_,_,zf,zg,zr,zs,_,zp,zq,zl,n⟩ := z
  rw [ua,ub] at n
  have zero : A.valuation (0:K)≤1 := by rw [map_zero];exact zero_le
  have one : A.valuation (1:K)≤1 := (map_one _).le
  have get (i : Fin 7) : reads A (base y w a b w.t⁻¹ i)
      (roof t 1 (red A w.t⁻¹) (red A 1) (red A 0) 0 i/54) :=
    D.read_main hc D.inv.1.le one zero i
  have jump (i : Fin 7) : reads A (lift y w a b i)
      (roof t 1 (red A 1) (red A 0) (red A 1) 0 i/54-
        roof t 1 (red A 0) (red A 0) (red A 1) 0 i/54) :=
    (D.read_main hc one zero one i).sub (D.read_main hc zero zero one i)
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  · have t := get 4
    rw [(red_vanish D.inv.1.le).mpr D.inv.1,red_one,red_zero] at t
    norm_num [roof,roof8,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t
  · have t := get 5
    rw [(red_vanish D.inv.1.le).mpr D.inv.1,red_one,red_zero] at t
    norm_num [roof,roof9,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t
  · have t := get 6
    rw [(red_vanish D.inv.1.le).mpr D.inv.1,red_one,red_zero] at t
    norm_num [roof,roof10,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t
  · have t := jump 4
    rw [red_one,red_zero] at t
    norm_num [roof,roof8,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t
  · have t := jump 5
    rw [red_one,red_zero] at t
    norm_num [roof,roof9,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t
  · have t := jump 6
    rw [red_one,red_zero] at t
    norm_num [roof,roof10,ua,ub,zf,zg,zs,zr,zp,zq,zl,n] at t
    exact t

#print axioms last
end Data
end Depth
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Octic.Jet
