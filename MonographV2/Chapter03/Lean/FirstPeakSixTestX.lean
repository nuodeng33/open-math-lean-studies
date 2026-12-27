import FirstPeakSixTestXTable
import FirstPeakSixColumn
import FirstPeakSixMixedRead

/-! Verify the first odd section over arbitrary square-zero inputs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.TestX
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨0,x 0*(algebraMap ℚ R (2/5)*x 1),0,x 2,0,0,0,0,x 3,0,0⟩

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

theorem prefix_eq : prefixT (poly x Y) (raw x) (0)=poly x T := by
  have z (p : Expr) (hp : Expr.agrees 1 p zro=true) : p.read x=0 :=
    (Expr.eq_of_agrees x hx hp).trans (zero_read _)
  have b (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (letter i)=true) :
      p.read x=x (i+1) := (Expr.eq_of_agrees x hx hp).trans (letter_read _ hi)
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact z (slot T 10) (by decide +kernel)
  · rw [←slot_read]
    have e := Expr.eq_of_agrees x hx (by decide +kernel :
      Expr.agrees 1 (slot T 9) (eps*(num (2/5)*letter 0))=true)
    rw [Expr.read_mul,Expr.read_mul,eps_read,num_read,letter_read x (by decide : 0<42)] at e
    exact e
  · rw [←slot_read];exact z (slot T 8) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 1 (by decide) (by decide +kernel)
  · rw [←readL x hx];exact z (L 5) (by decide +kernel)
  · rw [←readP x hx];exact z (P 11) (by decide +kernel)
  · rw [←readP x hx];exact z (P 10) (by decide +kernel)
  · rw [←readP x hx,v_eq x hx,←slot_read]
    rw [mul_zero];exact z (P 9) (by decide +kernel)

#print axioms target
#print axioms v_eq
#print axioms w_eq
#print axioms prefix_eq
end
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.TestX

/-! On the regular direction the reversed fifth row is independent of the reciprocal quotient, including a free constant shift. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
namespace TestX
variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)
include hx

omit [Nontrivial R] in
theorem U_eq : poly x U=wbar (poly x V) (poly x W) := by
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have z : value x []=0 := rfl
  have v6 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 6-slot W 2) zro=true)
  have v5 := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (slot V 5-slot W 1) zro=true)
  simp only [Expr.read_sub,slot_read,zero_read] at v6 v5
  rw [wbar,v6,v5]
  simp only [poly,U,List.map_cons,List.map_nil,slotPoly,z,o,map_zero,map_one,zero_mul,
    zero_add,add_zero]
  ring

theorem D_eq : (trial (poly x Y) (raw x) 0).D=poly x D := by
  have z : value x []=0 := rfl
  have v : value x [(262144,1)]=x 3 := letter_read x (by decide : 2<42)
  rw [trial,prefix_eq x hx]
  change dFactor (poly x T) _ 0 (x 3) 0 0=_
  rw [dFactor,map_zero,zero_mul,zero_mul,zero_mul,add_zero,add_zero,add_zero]
  simp only [poly,D,T,List.map_cons,List.map_nil,slotPoly,z,v,map_zero,zero_mul,
    add_zero,zero_add]
  ring

theorem R0 (i : ℕ) : value x (diff 1 Q V H0 i)=(shiftR0 (poly x Q) (poly x V)).coeff i := by
  rw [shiftR0,(division x hx (by decide) topV okV okH0 div4).2]
  exact value_diff x hx _ okV okH0 _

theorem R1 : value x (diff 1 Y1 V H1 5)=
    (shiftR1 (poly x Q) (poly x V) (poly x U)).coeff 5 := by
  rw [shiftR1,shiftH0,(division x hx (by decide) topV okV okH0 div4).1,
    ←product_eq x hx okU okH0,←mul1,(division x hx (by decide) topV okV okH1 div5).2]
  exact value_diff x hx _ okV okH1 _

theorem R2 : value x (diff 1 Y2 V H2 5)=
    (shiftR2 (poly x Q) (poly x V) (poly x U)).coeff 5 := by
  rw [shiftR2,shiftH1,shiftH0,(division x hx (by decide) topV okV okH0 div4).1,
    ←product_eq x hx okU okH0,←mul1,(division x hx (by decide) topV okV okH1 div5).1,
    ←product_eq x hx okU okH1,←mul2,(division x hx (by decide) topV okV okH2 div6).2]
  exact value_diff x hx _ okV okH2 _

theorem R3 : value x (diff 1 Y3 V H3 5)=
    (shiftR3 (poly x Q) (poly x V) (poly x U)).coeff 5 := by
  rw [shiftR3,shiftH2,shiftH1,shiftH0,(division x hx (by decide) topV okV okH0 div4).1,
    ←product_eq x hx okU okH0,←mul1,(division x hx (by decide) topV okV okH1 div5).1,
    ←product_eq x hx okU okH1,←mul2,(division x hx (by decide) topV okV okH2 div6).1,
    ←product_eq x hx okU okH2,←mul3,(division x hx (by decide) topV okV okH3 div7).2]
  exact value_diff x hx _ okV okH3 _

theorem read_reversed (a : R) :
    let d := trial (poly x Y) (raw x) 0
    d.rev a 5=algebraMap ℚ R (-1/5)*(x 0*x 1) ∧ (shiftR0 d.Q d.V).coeff 6=0 := by
  have v : (trial (poly x Y) (raw x) 0).V=poly x V := by
    rw [trial,prefix_eq x hx]
    exact v_eq x hx
  have q : (trial (poly x Y) (raw x) 0).Q=poly x Q := by
    rw [Division.Q,D_eq x hx]
    exact (division x hx (by decide) topD okD okQ div3).1
  have w : wbar (trial (poly x Y) (raw x) 0).V (trial (poly x Y) (raw x) 0).W=poly x U := by
    rw [v,trial,prefix_eq x hx,U_eq x hx]
    change wbar (poly x V) (wOf (poly x Y) (poly x T))=wbar (poly x V) (poly x W)
    rw [w_eq x hx]
  have z (p : RP) (h : Expr.agrees 1 (.lit p) zro=true) : value x p=0 :=
    (Expr.eq_of_agrees x hx h).trans (zero_read _)
  have m := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit (diff 1 Y3 V H3 5)) (num (-1/5)*(eps*letter 0))=true)
  rw [Expr.read_mul,Expr.read_mul,eps_read,letter_read x (by decide : 0<42),num_read] at m
  dsimp only [Division.rev]
  rw [w,q,v,←R0 x hx,←R1 x hx,←R2 x hx,←R3 x hx,←R0 x hx,
    z (diff 1 Q V H0 5) (by decide +kernel),z (diff 1 Y1 V H1 5) (by decide +kernel),
    z (diff 1 Y2 V H2 5) (by decide +kernel),mul_zero,mul_zero,mul_zero,zero_add,zero_add,
    zero_add]
  exact ⟨m,z _ (by decide +kernel)⟩

#print axioms U_eq
#print axioms D_eq
#print axioms read_reversed
end TestX
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! An integral quotient of norm one would still be seen on the reciprocal chart and violates its fifth row. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

theorem no_reciprocal {u a : K} {w : RowInput K}
    (hu : u≠0) (hb : w.b=(2/5)*u) (hf : w.f≠0) (hg : w.g=0)
    (hd : w.d=0) (ht : w.t=0) (hs : w.s=0) (hr : w.r=0)
    (eq : piece true (chartTarget u) (chartInput w) (embed K a) (line K*embed K 0) 2=0) :
    False := by
  let y : ℕ → DualNumber K
    | 0 => line K
    | 1 => embed K u
    | 2 => embed K w.f
    | 3 => embed K w.c
    | _ => 0
  have l : TestX.raw y=chartInput w := by
    have m : algebraMap ℚ (DualNumber K) (2/5)=embed K ((2/5):K) := by
      change embed K (algebraMap ℚ K (2/5))=_
      rw [show algebraMap ℚ K (2/5)=2/5 by norm_num]
    have v : embed K w.b=algebraMap ℚ (DualNumber K) (2/5)*embed K u := by rw [hb,map_mul,m]
    simp only [chartInput,v,hg,hd,ht,hs,hr,map_zero,mul_zero]
    rfl
  have h : y 0^(1+1)=0 := nil
  have r := (TestX.read_reversed y h (embed K a)).1
  rw [TestX.target y h,l] at r
  let d := trial (chartTarget u) (chartInput w) 0
  change d.rev (embed K a) 5=algebraMap ℚ (DualNumber K) (-1/5)*(line K*embed K u) at r
  rw [map_zero,mul_zero] at eq
  change embed K w.f*d.rev (embed K a) 5-line K*embed K w.g*d.rev (embed K a) 6=0 at eq
  rw [r,hg,map_zero,mul_zero,zero_mul,sub_zero] at eq
  have v : embed K ((-1/5:K))=algebraMap ℚ (DualNumber K) (-1/5) := by
    change _=embed K (algebraMap ℚ K (-1/5))
    rw [show algebraMap ℚ K (-1/5)= -1/5 by norm_num]
  have t : w.f*((-1/5:K)*u)=0 := by
    apply detect
    rw [map_mul,map_mul,v]
    linear_combination eq
  exact mul_ne_zero hf (mul_ne_zero (by norm_num) hu) t

theorem unit_excluded {u a : K} {w : RowInput K}
    (hu : u≠0) (ha : w.a=0) (hb : w.b=(2/5)*u) (hf : w.f≠0) (hg : w.g=0)
    (hd : w.d=0) (ht : w.t=0) (hs : w.s=0) (hr : w.r=0)
    (hl : limit true u w a 0 ∨ mixLimit true u (chosen w 0) a 0) :
    False := by
  rcases hl with l|l
  · exact no_reciprocal hu hb hf hg hd ht hs hr (interpret l ha 2)
  have e := (mixed_interpret l ha rfl).1 2 (by decide)
  exact no_reciprocal (w:=chosen w 0) hu hb hf hg hd ht hs hr e

#print axioms no_reciprocal
#print axioms unit_excluded
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
