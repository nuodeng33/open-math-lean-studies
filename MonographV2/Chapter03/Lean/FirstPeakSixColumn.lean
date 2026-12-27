import SixthBranchExpressions
import SixthRatJetLiteral
import FirstPeakSixRead
import FirstPeakSixLeadTable
import FirstPeakSteps

/-! Vocabulary for first-order polynomial checks with a distinguished square-zero coordinate. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
def eps : Expr := .lit [(1,1)]
def zro : Expr := .lit []
def letter (i : ℕ) : Expr := .lit (atom i 0)

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)

theorem zero_read : zro.read x=0 := rfl

theorem letter_read {i : ℕ} (hi : i<42) : (letter i).read x=x (i+1) := by
  change value x (atom i 0)=_
  rw [value_atom _ hi (by decide),pow_zero,one_mul]

theorem eps_read : eps.read x=x 0 := by
  change evalR 43 x [(1,1)]=_
  have a := evalMKey_single x 1 (by decide) 43 0 0 (by decide)
  rw [pow_one] at a
  rw [evalR_literal x 43 1 1 _ a,map_one,one_mul]

omit [Algebra ℚ R] in
theorem square_label (x : R) (u : R) :
    NormalB.target (labels (single u) x)=X^32+C (x*u)*X^29 := by
  rw [NormalB.target,NormalB.series,Finset.sum_eq_single (29 : Fin 31)]
  · rfl
  · intro j _ ne
    have h : j.val≠29 := by omega
    simp [labels,single,h]
  simp

#print axioms eps_read
#print axioms letter_read
#print axioms square_label
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Verify the first odd section over arbitrary square-zero inputs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Lead
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨0,x 0*x 2,x 3,x 4,x 0*x 5,0,0,0,0,0,0⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)

include hx

omit [Nontrivial R] in
theorem target : poly x Y=X^32+C (x 0*x 1)*X^29 := by
  have z : value x []=0 := rfl
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit [(65,1)]) (eps*letter 0)=true)
  rw [Expr.read_mul,eps_read,letter_read x (by decide : 0<42)] at e
  change value x [(65,1)]=x 0*x (0+1) at e
  simp only [poly,Y,List.map_cons,List.map_nil,slotPoly,z,o,e,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem v_eq : vOf (poly x Y) (poly x T)=poly x V := by
  rw [vOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).1]

theorem w_eq : wOf (poly x Y) (poly x T)=poly x W := by
  rw [wOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).1]

theorem readL (j : ℕ) : (L j).read x=(lOf (poly x Y) (poly x T)).coeff j := by
  rw [lOf,v_eq x hx,(division x hx (by decide) topV okV okW div2).2]
  exact value_diff x hx _ okV okW j

theorem readP (j : ℕ) : (P j).read x=(pOf (poly x Y) (poly x T)).coeff j := by
  rw [pOf,(division x hx (by decide) topT okT okM div0).1,
    (division x hx (by decide) topT okT okV div1).2]
  exact value_diff x hx _ okT okV j

theorem prefix_eq : prefixT (poly x Y) (raw x) (x 0*x 6)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 1 p zro=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (letter i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (letter_read _ hi)
  have w (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (eps*letter i)=true) :
      p.read x=x 0*x (i+1) := by
    rw [Expr.eq_of_agrees x hx hp,Expr.read_mul,eps_read,letter_read x hi]
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact z (slot T 10) (by decide +kernel)
  · rw [←slot_read];exact w (slot T 9) 1 (by decide) (by decide +kernel)
  · rw [←slot_read];exact b (slot T 8) 2 (by decide) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 3 (by decide) (by decide +kernel)
  · rw [←readL x hx];exact w (L 5) 4 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact w (P 11) 5 (by decide) (by decide +kernel)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    have e := Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 1 (P 9) (slot V 6*(eps*letter 5))=true)
    rw [Expr.read_mul,Expr.read_mul,eps_read,letter_read x (by decide : 5<42)] at e
    exact e

#print axioms target
#print axioms v_eq
#print axioms w_eq
#print axioms prefix_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Lead

/-! Leading identities for an independent prefix in a square-zero target. All F factors remain explicit. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
namespace Lead
variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)
include hx

theorem lead :
    let d := trial (X^32+C (x 0*x 1)*X^29) (raw x) (x 0*x 6)
    d.H=0 ∧ 2*d.J= -(x 0*x 6) ∧ 3*d.N= -2*x 4*(x 0*x 5) := by
  have h := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 3-slot V 6*slot W 1-slot V 5*slot W 2+
      num 2*slot W 2*slot W 1) zro=true)
  have j := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (num 2*(L 3-slot W 2*(eps*letter 4)-slot W 1*letter 3))
      (zro-eps*letter 5)=true)
  have n := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (num 3*(slot V 4*(eps*letter 5)-P 7))
      ((zro-num 2)*letter 3*(eps*letter 4))=true)
  simp only [Expr.read_add,Expr.read_mul,Expr.read_sub,num_read,slot_read,zero_read,
    eps_read,letter_read x (by decide : 5<42),letter_read x (by decide : 4<42),
    letter_read x (by decide : 3<42),map_ofNat,zero_sub,←v_eq x hx,←w_eq x hx,
    readL x hx,readP x hx] at h j n
  dsimp only
  rw [←target x hx,trial,prefix_eq x hx]
  exact ⟨h,j,n⟩

omit hx in
theorem arbitrary (o u b d f g t c s r p : R) (ho : o^2=0) :
    let y : RowInput R := ⟨0,o*b,d,f,o*g,0,t,0,c,s,o*r⟩
    let a := trial (X^32+C (o*u)*X^29) y (o*p)
    a.H=0 ∧ 2*a.J= -(o*p) ∧ 3*a.N= -2*f*(o*g) := by
  let v : ℕ → R
    | 0 => o
    | 1 => u
    | 2 => b
    | 3 => d
    | 4 => f
    | 5 => g
    | 6 => p
    | _ => 0
  exact lead v ho

#print axioms lead
#print axioms arbitrary
end Lead
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The seven scalar equations seed eleven homogeneous rows. This identification uses no division by an odd column. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
variable {K : Type} [Field K] [CharZero K] (x : ℕ → K)

theorem integer_odd {p : RP} {q : Integer.IP} (n : ℚ) (e : scaleRat n p=Integer.rat q)
    (h : value x p=0) : Integer.read x q=0 := by
  change evalR 43 x p=0 at h
  rw [←Integer.read_rat,←e,evalR_scale,h,mul_zero]

theorem integer_even (hx : x 0^(0+1)=0) {p : RP} {q : Integer.IP}
    (n : ℚ) (k : ℕ) (e : Expr.agrees 0 (num n*Expr.lit p*letter k) (.lit (Integer.rat q))=true)
    (h : value x p=0) : Integer.read x q=0 := by
  have v := Expr.eq_of_agrees x hx e
  rw [Expr.read_mul,Expr.read_mul] at v
  change _*value x p*_ = evalR 43 x (Integer.rat q) at v
  rw [Integer.read_rat,h,mul_zero,zero_mul] at v
  exact v.symm

theorem extract (hx : x 0^(0+1)=0) (p : Integer.IP) (e : Expr)
    (a : Expr.agrees 0 (.lit (Integer.rat p)) e=true) (h : Integer.read x p=0) : e.read x=0 := by
  rw [←Expr.eq_of_agrees x hx a]
  change evalR 43 x (Integer.rat p)=_
  rw [Integer.read_rat,h]

#print axioms integer_odd
#print axioms integer_even
#print axioms extract
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
