import FirstPeakSixWord
import FirstPeakSixMixedRead

/-! Extract the c-dependent monomials by comparing two finite charts on the same odd direction. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet MultiplicationBudget.BReflection.TransferBase64
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def slice (m : ℕ) := ((m/64)/64)%64
def part : RP → RP
  | [] => []
  | (m,c)::t => if slice m=0 then part t else (m,c)::part t

def Related (x y : ℕ → K) : Prop :=
  y 2=0 ∧ ∀ i : ℕ, i≠2 → y i=x i

omit [CharZero K] in
theorem same_tail {x y : ℕ → K} (h : Related x y) :
    ∀ n i m : ℕ, 3 ≤ i → evalMKey y n i m=evalMKey x n i m
  | 0,_,_,_ => rfl
  | n+1,i,m,_ => by
    rw [evalMKey,evalMKey,h.2 i (by omega),same_tail h n _ _ (by omega)]

omit [CharZero K] in
theorem keys {x y : ℕ → K} (h : Related x y) (m : ℕ) :
    evalMKey y 43 0 m=if slice m=0 then evalMKey x 43 0 m else 0 := by
  have t := same_tail h 40 3 (m/64/64/64) le_rfl
  change y 0^(m%64)*(y 1^(m/64%64)*(y 2^slice m*evalMKey y 40 3 (m/64/64/64))) =
    if slice m=0 then x 0^(m%64)*(x 1^(m/64%64)*(x 2^slice m*evalMKey x 40 3 (m/64/64/64))) else 0
  rw [h.2 0 (by decide),h.2 1 (by decide),h.1,t]
  split
  · rename_i g
    rw [g,pow_zero,pow_zero]
  rename_i g
  rw [zero_pow g,zero_mul,mul_zero,mul_zero]

theorem selection {x y : ℕ → K} (h : Related x y) :
    ∀ p : RP, value x p-value y p=value x (part p)
  | [] => sub_zero _
  | (m,c)::t => by
    have g := selection h t
    unfold Source.Calc.value at g ⊢
    rw [part,evalR,evalR,keys h m]
    split
    · linear_combination g
    rw [evalR]
    linear_combination g

theorem even_part {x y : ℕ → K} (h : Related x y) (e : Expr) (p : RP)
    (a : closed p=true) (b : Expr.agrees 1 e (.lit p)=true)
    (q : e.read (jets x)=e.read (jets y)) : value x (part p)=0 := by
  rw [←selection h p,sub_eq_zero]
  rw [Expr.eq_of_agrees (jets x) (jets_nil x) b,Expr.eq_of_agrees (jets y) (jets_nil y) b] at q
  change value (jets x) p=value (jets y) p at q
  rw [natural _ _ a,natural _ _ a] at q
  exact (embed K).injective q

theorem odd_part {x y : ℕ → K} (h : Related x y) (e : Expr) (p : RP)
    (a : closed p=true) (b : Expr.agrees 1 e (eps*Expr.lit p)=true)
    (q : e.read (jets x)=e.read (jets y)) : value x (part p)=0 := by
  rw [←selection h p]
  rw [Expr.eq_of_agrees (jets x) (jets_nil x) b,Expr.eq_of_agrees (jets y) (jets_nil y) b,
    Expr.read_mul,Expr.read_mul,eps_read,eps_read] at q
  change Direction.line K*value (jets x) p=Direction.line K*value (jets y) p at q
  rw [natural _ _ a,natural _ _ a] at q
  apply detect
  rw [map_sub,mul_sub,q,sub_self]

omit [CharZero K] in
theorem word_related (u b : K) (w : RowInput K) (hc : w.c=0) :
    Related (word u b {w with c:=1}) (word u b w) := by
  refine ⟨hc,?_⟩
  intro i hi
  match i with
  | 0 | 1 => rfl
  | 2 => exact (hi rfl).elim
  | 3 | 4 | 5 | 6 | 7 | 8 | _+9 => rfl

#print axioms keys
#print axioms selection
#print axioms even_part
#print axioms odd_part
#print axioms word_related
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Recover the constant-pole slopes by subtracting two actual projected rows on the square-zero chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc
namespace Polar
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Slopes (x : ℕ → K) := value x (part low9)=0 ∧
    value x (part low7)=0 ∧
    value x (part low5)=0

theorem to_chart {u : K} {w : RowInput K} (hb : w.b=(3/8)*u) :
    let v := word u w.g w
    trial (poly (jets v) Y) (raw (jets v)) 0=chart u w 0 := by
  let v := word u w.g w
  have e : raw (jets v)=chartInput w := by
    have m : algebraMap ℚ (DualNumber K) (3/8)=embed K ((3/8):K) := by
      change embed K (algebraMap ℚ K (3/8))=_
      rw [show algebraMap ℚ K (3/8)=3/8 by norm_num]
    have l : embed K w.b=algebraMap ℚ (DualNumber K) (3/8)*embed K u := by rw [hb,map_mul,m]
    rw [chartInput,l]
    rfl
  change trial (poly (jets v) Y) (raw (jets v)) 0=chart u w 0
  rw [e,target _ (jets_nil v),chart,map_zero,mul_zero]
  rfl

theorem mixed_slopes {u : K} {w : RowInput K} (hc : w.c=0) (hb : w.b=(3/8)*u)
    (hm : Mixed (chart u w 0) (chart u (chosen w 1) 0) 0) :
    Slopes (word u w.g (chosen w 1)) := by
  let x := word u w.g (chosen w 1)
  let y := word u w.g w
  have r : Related x y := word_related u w.g w hc
  have e (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      (row i).read (jets x)=(row i).read (jets y) := by
    rw [row_eq _ (jets_nil x),row_eq _ (jets_nil y)]
    have a : trial (poly (jets x) Y) (raw (jets x)) 0=chart u (chosen w 1) 0 :=
      to_chart (w:=chosen w 1) (u:=u) hb
    have b : trial (poly (jets y) Y) (raw (jets y)) 0=chart u w 0 :=
      to_chart (w:=w) (u:=u) hb
    rw [a,b]
    have t := hm i hi
    rw [zero_sub,neg_one_mul,←sub_eq_add_neg] at t
    exact sub_eq_zero.mp t
  exact ⟨odd_part r (row 9) low9 (by decide +kernel) (by decide +kernel) (e 9 (by decide)),
    odd_part r (row 7) low7 (by decide +kernel) (by decide +kernel) (e 7 (by decide)),
    odd_part r (row 5) low5 (by decide +kernel) (by decide +kernel) (e 5 (by decide))⟩

#print axioms to_chart
#print axioms mixed_slopes
end Polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Recover the constant-pole slopes by subtracting two actual projected rows on the square-zero chart. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc
namespace Regular
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Slopes (x : ℕ → K) := value x (part low9)=0 ∧
    value x (part low6)=0 ∧
    value x (part low5)=0 ∧
    value x (part low3)=0

theorem to_chart {u : K} {w : RowInput K} (hb : w.g=0) :
    let v := word u w.b w
    trial (poly (jets v) Y) (raw (jets v)) 0=chart u w 0 := by
  let v := word u w.b w
  have e : raw (jets v)=chartInput w := by
    rw [chartInput,hb,map_zero,mul_zero]
    rfl
  change trial (poly (jets v) Y) (raw (jets v)) 0=chart u w 0
  rw [e,target _ (jets_nil v),chart,map_zero,mul_zero]
  rfl

theorem mixed_slopes {u : K} {w : RowInput K} (hc : w.c=0) (hb : w.g=0)
    (hm : Mixed (chart u w 0) (chart u (chosen w 1) 0) 0) :
    Slopes (word u w.b (chosen w 1)) := by
  let x := word u w.b (chosen w 1)
  let y := word u w.b w
  have r : Related x y := word_related u w.b w hc
  have e (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      (row i).read (jets x)=(row i).read (jets y) := by
    rw [row_eq _ (jets_nil x),row_eq _ (jets_nil y)]
    have a : trial (poly (jets x) Y) (raw (jets x)) 0=chart u (chosen w 1) 0 :=
      to_chart (w:=chosen w 1) (u:=u) hb
    have b : trial (poly (jets y) Y) (raw (jets y)) 0=chart u w 0 :=
      to_chart (w:=w) (u:=u) hb
    rw [a,b]
    have t := hm i hi
    rw [zero_sub,neg_one_mul,←sub_eq_add_neg] at t
    exact sub_eq_zero.mp t
  exact ⟨odd_part r (row 9) low9 (by decide +kernel) (by decide +kernel) (e 9 (by decide)),
    even_part r (row 6) low6 (by decide +kernel) (by decide +kernel) (e 6 (by decide)),
    odd_part r (row 5) low5 (by decide +kernel) (by decide +kernel) (e 5 (by decide)),
    odd_part r (row 3) low3 (by decide +kernel) (by decide +kernel) (e 3 (by decide))⟩

#print axioms to_chart
#print axioms mixed_slopes
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Constant slopes in the polar quotient chart. The eighth coefficient may also be a unit at the start. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc
namespace Polar
theorem check9 : Expr.agrees 0 (num 1*Expr.lit (part low9))
    (letter 1*(num 2*letter 6))=true := by decide +kernel

theorem check7 : Expr.agrees 0 (num 6*Expr.lit (part low7))
    (letter 1*(num 3*letter 2*letter 4-num 4*letter 5*letter 7))=true := by decide +kernel

theorem check5 : Expr.agrees 0 (num 24*Expr.lit (part low5))
    (letter 1*(letter 4*letter 7*letter 7-num 48*letter 3*letter 3*letter 5-num 96*letter 3*letter 6-num 48*letter 0*letter 5))=true := by decide +kernel

theorem derivative {K : Type} [Field K] [CharZero K] {u p : K} {w : RowInput K}
    (hl : mixLimit true u w 0 p) (ha : w.a=0) (hc : w.c=0) (hs : w.s=0) (hf : w.f≠0)
    (h : u≠0 ∨ w.b≠0 ∨ w.g≠0 ∨ p≠0 ∨ w.r≠0) : False := by
  obtain ⟨hp,hb,hm⟩ := mixed_polar hl ha hc hf
  let x := word u w.g (chosen w 1)
  have hx : x 0^(0+1)=0 := by rw [pow_one];rfl
  have q := mixed_slopes hc hb hm
  obtain ⟨e9,e7,e5⟩ := q
  have q9 := (Expr.eq_of_agrees x hx check9).symm
  change (Expr.lit (part low9)).read x=0 at e9
  have q7 := (Expr.eq_of_agrees x hx check7).symm
  change (Expr.lit (part low7)).read x=0 at e7
  have q5 := (Expr.eq_of_agrees x hx check5).symm
  change (Expr.lit (part low5)).read x=0 at e5
  have v0 : (letter 0).read x=w.t := letter_read _ (by decide : 0<42)
  have v1 : (letter 1).read x=1 := letter_read _ (by decide : 1<42)
  have v2 : (letter 2).read x=w.s := letter_read _ (by decide : 2<42)
  have v3 : (letter 3).read x=w.d := letter_read _ (by decide : 3<42)
  have v4 : (letter 4).read x=u := letter_read _ (by decide : 4<42)
  have v5 : (letter 5).read x=w.g := letter_read _ (by decide : 5<42)
  have v6 : (letter 6).read x=w.r := letter_read _ (by decide : 6<42)
  have v7 : (letter 7).read x=w.f := letter_read _ (by decide : 7<42)
  simp only [Expr.read_mul,Expr.read_sub,num_read,map_ofNat,
    e9,e7,e5,v0,v1,v2,v3,v4,v5,v6,v7,hs,mul_zero,zero_mul,one_mul] at q9 q7 q5
  have r : w.r=0 := by linear_combination q9/2
  have g : w.g*w.f=0 := by linear_combination -q7/4
  have gn := (mul_eq_zero.mp g).resolve_right hf
  rw [gn,r] at q5
  have a : u*w.f*w.f=0 := by linear_combination q5
  have z := (mul_eq_zero.mp ((mul_eq_zero.mp a).resolve_right hf)).resolve_right hf
  rw [z,mul_zero] at hb
  simp [z,gn,hb,hp,r] at h

#print axioms check9
#print axioms check7
#print axioms check5
#print axioms derivative
end Polar
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! Constant slopes in the regular quotient chart. The eighth coefficient may also be a unit at the start. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc
namespace Regular
theorem check9 : Expr.agrees 0 (num 1*Expr.lit (part low9))
    (letter 1*(num 2*letter 6))=true := by decide +kernel

theorem check6 : Expr.agrees 0 (num 1*Expr.lit (part low6))
    (letter 1*(zro-num 2*letter 3*letter 3*letter 7-num 4*letter 2*letter 3-num 2*letter 0*letter 7))=true := by decide +kernel

theorem check5 : Expr.agrees 0 (num 3*Expr.lit (part low5))
    (letter 1*(num 120*letter 3*letter 3*letter 3*letter 5-num 45*letter 3*letter 3*letter 3*letter 4-num 12*letter 3*letter 6-num 5*letter 5*letter 7*letter 7+num 2*letter 4*letter 7*letter 7))=true := by decide +kernel

theorem check3 : Expr.agrees 0 (num 3*Expr.lit (part low3))
    (letter 1*(num 102*letter 3*letter 3*letter 5*letter 7-num 39*letter 3*letter 3*letter 4*letter 7-num 18*letter 0*letter 5*letter 7+num 6*letter 0*letter 4*letter 7-num 4*letter 6*letter 7-num 24*letter 2*letter 3*letter 4+num 60*letter 2*letter 3*letter 5))=true := by decide +kernel

theorem derivative {K : Type} [Field K] [CharZero K] {u a p : K} {w : RowInput K}
    (hl : mixLimit false u w a p) (ha : w.a=0) (hc : w.c=0) (hs : w.s=0) (hf : w.f≠0)
    (h : u≠0 ∨ w.b≠0 ∨ w.g≠0 ∨ p≠0 ∨ w.r≠0) : u≠0 ∧ 5*w.b=2*u ∧ w.g=0 ∧ p=0 ∧ w.r=0 ∧ w.d=0 ∧ w.t=0 := by
  obtain ⟨hp,hb,hm⟩ := mixed_regular hl ha hc hf
  let x := word u w.b (chosen w 1)
  have hx : x 0^(0+1)=0 := by rw [pow_one];rfl
  have q := mixed_slopes hc hb hm
  obtain ⟨e9,e6,e5,e3⟩ := q
  have q9 := (Expr.eq_of_agrees x hx check9).symm
  change (Expr.lit (part low9)).read x=0 at e9
  have q6 := (Expr.eq_of_agrees x hx check6).symm
  change (Expr.lit (part low6)).read x=0 at e6
  have q5 := (Expr.eq_of_agrees x hx check5).symm
  change (Expr.lit (part low5)).read x=0 at e5
  have q3 := (Expr.eq_of_agrees x hx check3).symm
  change (Expr.lit (part low3)).read x=0 at e3
  have v0 : (letter 0).read x=w.t := letter_read _ (by decide : 0<42)
  have v1 : (letter 1).read x=1 := letter_read _ (by decide : 1<42)
  have v2 : (letter 2).read x=w.s := letter_read _ (by decide : 2<42)
  have v3 : (letter 3).read x=w.d := letter_read _ (by decide : 3<42)
  have v4 : (letter 4).read x=u := letter_read _ (by decide : 4<42)
  have v5 : (letter 5).read x=w.b := letter_read _ (by decide : 5<42)
  have v6 : (letter 6).read x=w.r := letter_read _ (by decide : 6<42)
  have v7 : (letter 7).read x=w.f := letter_read _ (by decide : 7<42)
  simp only [Expr.read_mul,Expr.read_add,Expr.read_sub,num_read,map_ofNat,zero_read,
    e9,e6,e5,e3,v0,v1,v2,v3,v4,v5,v6,v7,hs,mul_zero,zero_mul,one_mul] at q9 q6 q5 q3
  have r : w.r=0 := by linear_combination q9/2
  have t : w.t= -w.d^2 := by
    have v : (w.t+w.d^2)*w.f=0 := by linear_combination -q6/2
    exact eq_neg_of_add_eq_zero_left ((mul_eq_zero.mp v).resolve_right hf)
  rw [r] at q5
  rw [r,t] at q3
  have d : w.d^2*(8*w.b-3*u)*w.f=0 := by linear_combination q3/15
  have m := (mul_eq_zero.mp d).resolve_right hf
  have e : (2*u-5*w.b)*w.f*w.f=0 := by linear_combination q5-15*w.d*m
  have b : 5*w.b=2*u := (sub_eq_zero.mp
    ((mul_eq_zero.mp ((mul_eq_zero.mp e).resolve_right hf)).resolve_right hf)).symm
  have n : u≠0 := by
    intro k
    have y : w.b=0 := by rw [k] at b;linear_combination b/5
    simp [k,y,hb,hp,r] at h
  have y : 8*w.b-3*u≠0 := by
    intro k
    exact n (by linear_combination 5*k-8*b)
  have z := eq_zero_of_pow_eq_zero ((mul_eq_zero.mp m).resolve_right y)
  exact ⟨n,b,hb,hp,r,z,by rw [t,z];norm_num⟩

#print axioms check9
#print axioms check6
#print axioms check5
#print axioms check3
#print axioms derivative
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
