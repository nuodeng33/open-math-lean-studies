import FirstPeakSixRegularTable
import FirstPeakSixColumn
import FirstPeakSixStrip
import FirstPeakSixPolarProjection

/-! Verify the first odd section over arbitrary square-zero inputs. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Regular
open Polynomial OrderedB BRowBridge
open MF25.ReflectionSixthPacket Source Source.Calc RatJet
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 44000

def L (j : ℕ) := Expr.lit (diff 1 T V W j)
def P (j : ℕ) := Expr.lit (diff 1 M T V j)
def raw {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R) : RowInput R :=
  ⟨0,x 0*x 6,x 4,x 8,0,0,x 1,0,x 2,x 3,x 0*x 7⟩

variable {R : Type} [CommRing R] [Algebra ℚ R] [Nontrivial R]
    (x : ℕ → R) (hx : x 0^(1+1)=0)

include hx

omit [Nontrivial R] in
theorem target : poly x Y=X^32+C (x 0*x 5)*X^29 := by
  have z : value x []=0 := rfl
  have o : value x [(0,1)]=1 := (value_const x 1).trans (map_one _)
  have e := Expr.eq_of_agrees x hx (by decide +kernel :
    Expr.agrees 1 (.lit [(1073741825,1)]) (eps*letter 4)=true)
  rw [Expr.read_mul,eps_read,letter_read x (by decide : 4<42)] at e
  change value x [(1073741825,1)]=x 0*x (4+1) at e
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
  have w (p : Expr) (i : ℕ) (hi : i<42) (hp : Expr.agrees 1 p (eps*letter i)=true) :
      p.read x=x 0*x (i+1) := by
    rw [Expr.eq_of_agrees x hx hp,Expr.read_mul,eps_read,letter_read x hi]
  refine free_eq (centered x (by decide) topY) _ _
    ⟨centered x (by decide) topT,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_,?_⟩
  · rw [←slot_read];exact z (slot T 10) (by decide +kernel)
  · rw [←slot_read];exact w (slot T 9) 5 (by decide) (by decide +kernel)
  · rw [←slot_read];exact b (slot T 8) 3 (by decide) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 4) (by decide +kernel)
  · rw [←slot_read];exact z (slot T 0) (by decide +kernel)
  · rw [←readL x hx];exact z (L 7) (by decide +kernel)
  · rw [←readL x hx];exact b (L 6) 7 (by decide) (by decide +kernel)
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
end MultiplicationBudget.BReflection.GeometricMass.Peak.Direction.Regular

/-! Projection of the square-zero section onto the seven scalar equations. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc RatJet
namespace Regular
set_option maxHeartbeats 6000000

def Dslot (i : ℕ) :=
  slot T i+letter 0*slot W i+(if i=2 then letter 2 else zro)+
    (if i=1 then eps*letter 6 else zro)+(if i=0 then letter 1 else zro)
def testD : Bool := (List.range 13).all fun j => Expr.agrees 1 (slot D j) (Dslot j)
def rem (i : ℕ) := Expr.lit (diff 1 Y D Q i)
def row (i : ℕ) := rem i-rem 8*slot V i

theorem agreesD : testD=true := by decide +kernel

variable {R : Type} [CommRing R] [Algebra ℚ R] (x : ℕ → R)

theorem read_ite (b : Prop) [Decidable b] (p q : Expr) :
    (if b then p else q).read x=if b then p.read x else q.read x := by split <;> rfl

theorem read_Dslot (i : ℕ) :
    (Dslot i).read x=(dFactor (poly x T) (poly x W) (raw x).t (raw x).c
      (raw x).s (raw x).r).coeff i := by
  rw [dFactor,coeff_add,coeff_add,coeff_add,coeff_add,coeff_C_mul,coeff_C_mul_X_pow,
    coeff_C_mul,coeff_X,coeff_C]
  simp only [Dslot,Expr.read_add,Expr.read_mul,slot_read,read_ite,zero_read,eps_read,
    letter_read x (by decide : 0<42),letter_read x (by decide : 2<42),
    letter_read x (by decide : 6<42),letter_read x (by decide : 1<42)]
  rw [mul_ite,mul_one,mul_zero]
  rfl

section
variable [Nontrivial R] (hx : x 0^(1+1)=0)
include hx

theorem D_eq : (trial (poly x Y) (raw x) 0).D=poly x D := by
  let d := trial (poly x Y) (raw x) 0
  ext i
  by_cases hi : i<13
  · have e := Expr.eq_of_agrees x hx (List.all_eq_true.mp agreesD i (List.mem_range.mpr hi))
    rw [slot_read,read_Dslot,←w_eq x hx] at e
    rw [trial,prefix_eq x hx]
    exact e.symm
  · have ht : Centered d.T 12 := prefix_top _ _ _
    have h : Centered d.D 12 :=
      dFactor_center ht (w_top (centered x (by decide) topY) ht) _ _ _ _
    rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt (by omega)),
      coeff_eq_zero_of_natDegree_lt ((centered x (by decide) topD).degree.trans_lt (by omega))]

theorem R_eq (j : ℕ) : (rem j).read x=(trial (poly x Y) (raw x) 0).Remainder.coeff j := by
  rw [Division.Remainder,D_eq x hx]
  change _=(poly x Y %ₘ poly x D).coeff j
  rw [(division x hx (by decide) topD okD okQ div3).2]
  exact value_diff x hx _ okD okQ j

theorem row_eq (j : ℕ) : (row j).read x=(trial (poly x Y) (raw x) 0).projected j := by
  rw [row,Expr.read_sub,Expr.read_mul,R_eq x hx,R_eq x hx,slot_read,←v_eq x hx,
    trial,prefix_eq x hx]
  rfl
end

variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def Rows (v : ℕ → K) :=
    value v low11=0 ∧ value v low10=0 ∧ value v low9=0 ∧ value v low7=0 ∧
    value v low6=0 ∧ value v low5=0 ∧ value v low3=0

theorem proven_low (v : ℕ → K)
    (h : Low (trial (poly (jets v) Y) (raw (jets v)) 0)) : Rows v := by
  have z (i : ℕ) (hi : i=11 ∨ i=10 ∨ i=9 ∨ i=7 ∨ i=6 ∨ i=5 ∨ i=3) :
      (row i).read (jets v)=0 := (row_eq _ (jets_nil v) i).trans (h i hi)
  exact ⟨odd_read v (row 11) low11 (by decide +kernel) (by decide +kernel) (z 11 (by decide)),
    even_read v (row 10) low10 (by decide +kernel) (by decide +kernel) (z 10 (by decide)),
    odd_read v (row 9) low9 (by decide +kernel) (by decide +kernel) (z 9 (by decide)),
    odd_read v (row 7) low7 (by decide +kernel) (by decide +kernel) (z 7 (by decide)),
    even_read v (row 6) low6 (by decide +kernel) (by decide +kernel) (z 6 (by decide)),
    odd_read v (row 5) low5 (by decide +kernel) (by decide +kernel) (z 5 (by decide)),
    odd_read v (row 3) low3 (by decide +kernel) (by decide +kernel) (z 3 (by decide))⟩

#print axioms agreesD
#print axioms D_eq
#print axioms row_eq
#print axioms proven_low
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! With d, s and t zero the ninth and third odd rows independently determine c if the linear displacement survives. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
open Source.Calc
namespace Regular
def pad90 : Expr := .lit [(1124073472,-45), (68769808384,120), (562951027163136,2), (563018672898048,-5)]
def pad92 : Expr := .lit [(1074003968,3), (68719738880,-9)]
def pad93 : Expr := .lit [(1140850688,36), (68786585600,-96), (4398080065536,12), (562951043940352,-11/2), (563018689675264,15)]
def pad30 : Expr := .lit [(1074004032,81), (1107558400,-1053), (68719738944,-243), (68753293312,2754), (4398046773248,-108), (281476050456576,54), (281476067229760,162), (281476100784128,-1143), (281543696191488,-162), (281543712964672,-486), (281543746519040,3024), (285873039998976,-162), (844426003873792,-4), (844493649608704,12)]
def pad32 : Expr := .lit [(1090523136,-216), (1140850688,594), (68736258048,540), (68786585600,-1593), (4398080065536,162), (281476050714624,9), (281543696449536,-27)]
def pad33 : Expr := .lit [(281476067233792,-351), (281476117561344,423), (281543712968704,918), (281543763296256,-1134), (285873056776192,126), (844426020651008,3/2), (844493666385920,-3)]

theorem ninth : Expr.agrees 0 (num 3*Expr.lit low9)
    (letter 0*pad90+letter 2*pad92+letter 3*pad93+
      (num 6*letter 1-letter 7*letter 7)*letter 6)=true := by decide +kernel

theorem third : Expr.agrees 0 (num 27*Expr.lit low3)
    (letter 0*pad30+letter 2*pad32+letter 3*pad33+
      (letter 7*letter 7-num 36*letter 1)*letter 7*letter 6)=true := by decide +kernel

theorem no_linear {K : Type} [Field K] [CharZero K] (x : ℕ → K)
    (hx : x 0=0) (hf : x 8≠0) (h : Rows x) (hd : x 4=0) (hs : x 3=0) (ht : x 1=0) :
    x 7=0 := by
  obtain ⟨_,_,q,_,_,_,r⟩ := h
  have e : x 0^(0+1)=0 := by rw [pow_one,hx]
  have a := Expr.eq_of_agrees x e ninth
  have b := Expr.eq_of_agrees x e third
  change (Expr.lit low9).read x=0 at q
  change (Expr.lit low3).read x=0 at r
  simp only [Expr.read_mul,Expr.read_add,Expr.read_sub,q,r,letter_read x (by decide : 0<42),
    letter_read x (by decide : 1<42),letter_read x (by decide : 2<42),
    letter_read x (by decide : 3<42),letter_read x (by decide : 6<42),
    letter_read x (by decide : 7<42),num_read,map_ofNat,show 0+1=1 from rfl,show 2+1=3 from rfl,
    show 3+1=4 from rfl,ht,hs,hd,mul_zero,zero_mul,zero_add] at a b
  by_contra hn
  have m : 6*x 2-x 8*x 8=0 := (mul_eq_zero.mp a.symm).resolve_right hn
  have n : x 8*x 8-36*x 2=0 :=
    (mul_eq_zero.mp ((mul_eq_zero.mp b.symm).resolve_right hn)).resolve_right hf
  exact mul_ne_zero hf hf (by linear_combination -(n+6*m)/5)

#print axioms ninth
#print axioms third
#print axioms no_linear
end Regular
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak

/-! The two choices of the free odd column are determined by the original quotient. -/
namespace MultiplicationBudget.BReflection.GeometricMass.Peak
open Polynomial OrderedB BRowBridge Semilinear StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 33000
open IsLocalRing MF25.ReflectionSixthPacket Source
namespace Direction
variable {K : Type} [Field K] [CharZero K]
local instance : Algebra ℚ (DualNumber K) := secondDualRatAlgebra _

def word (u v : K) (w : RowInput K) : ℕ → K
  | 1 => w.t
  | 2 => w.c
  | 3 => w.s
  | 4 => w.d
  | 5 => u
  | 6 => v
  | 7 => w.r
  | 8 => w.f
  | _ => 0

variable {u p a : K} {w : RowInput K}

theorem polar_word (h : limit true u w 0 p) (ha : w.a=0) (hf : w.f≠0) :
    p=0 ∧ w.b=(3/8)*u ∧ Polar.Rows (word u w.g w) := by
  obtain ⟨hp,hb,hl⟩ := polar h ha hf
  let v := word u w.g w
  have e : Polar.raw (jets v)=chartInput w := by
    have m : algebraMap ℚ (DualNumber K) (3/8)=embed K ((3/8):K) := by
      change embed K (algebraMap ℚ K (3/8))=_
      rw [map_div₀,map_ofNat,map_ofNat]
    have l : embed K w.b=algebraMap ℚ (DualNumber K) (3/8)*embed K u := by rw [hb,map_mul,m]
    rw [chartInput,l]
    rfl
  refine ⟨hp,hb,Polar.proven_low v ?_⟩
  rw [e,Polar.target _ (jets_nil v)]
  rw [chart,map_zero,mul_zero] at hl
  exact hl

theorem regular_word (h : limit false u w a p) (ha : w.a=0) (hf : w.f≠0) :
    p=0 ∧ w.g=0 ∧ Regular.Rows (word u w.b w) := by
  obtain ⟨hp,hg,hl⟩ := regular h ha hf
  let v := word u w.b w
  have e : Regular.raw (jets v)=chartInput w := by
    rw [chartInput,hg,map_zero,mul_zero]
    rfl
  refine ⟨hp,hg,Regular.proven_low v ?_⟩
  rw [e,Regular.target _ (jets_nil v)]
  rw [chart,map_zero,mul_zero] at hl
  exact hl

#print axioms polar_word
#print axioms regular_word
end Direction
end
end MultiplicationBudget.BReflection.GeometricMass.Peak
