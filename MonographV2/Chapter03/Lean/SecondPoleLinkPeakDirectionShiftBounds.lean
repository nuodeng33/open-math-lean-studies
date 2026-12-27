import SecondPoleLinkPeakDirectionWeights
import SecondPoleLinkPeakDirectionTRows
import SecondPoleLinkPeakDirectionCResolve

/- Initial coefficients of individual polynomial expressions. A strict
weight gain contributes zero to an earlier layer. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


variable {n : ℕ} {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {w : Fin n→ℕ} {x : Fin n→K}

def Leads (p : Scaling V w x) (j : ℕ) (b : K)
    (z : ResidueField V.valuationSubring) : Prop :=
  ∃ t : V.valuationSubring,b=p.q^j*(t:K) ∧ residue V.valuationSubring t=z

namespace Leads
variable {p : Scaling V w x} {i j : ℕ} {a b : K}
    {y z : ResidueField V.valuationSubring}

theorem add (e : Leads p i a y) (f : Leads p i b z) : Leads p i (a+b) (y+z) := by
  obtain ⟨m,rfl,rfl⟩ := e
  obtain ⟨u,rfl,rfl⟩ := f
  exact ⟨m+u,(mul_add _ _ _).symm,map_add _ _ _⟩

theorem sub (e : Leads p i a y) (f : Leads p i b z) : Leads p i (a-b) (y-z) := by
  obtain ⟨m,rfl,rfl⟩ := e
  obtain ⟨u,rfl,rfl⟩ := f
  exact ⟨m-u,(mul_sub _ _ _).symm,map_sub _ _ _⟩

theorem mul (e : Leads p i a y) (f : Leads p j b z) : Leads p (i+j) (a*b) (y*z) := by
  obtain ⟨m,rfl,rfl⟩ := e
  obtain ⟨u,rfl,rfl⟩ := f
  refine ⟨m*u,?_,map_mul _ _ _⟩
  rw [pow_add]
  change _=p.q^i*p.q^j*((m:K)*(u:K))
  ring

theorem advance (e : Leads p i a y) (h : j < i) : Leads p j a 0 := by
  obtain ⟨m,rfl,_⟩ := e
  let r : V.valuationSubring := ⟨p.q,p.small.le⟩
  have q : residue V.valuationSubring r=0 := (ground_lift V r).symm.trans (ground_small V p.small)
  refine ⟨r^(i-j)*m,?_,?_⟩
  · change _=p.q^j*(p.q^(i-j)*(m:K))
    rw [←mul_assoc,←pow_add,Nat.add_sub_of_le h.le]
  rw [map_mul,map_pow,q,zero_pow (by omega : i-j≠0),zero_mul]

theorem zero (e : Leads p i a y) (h : a=0) : y=0 := by
  obtain ⟨m,k,rfl⟩ := e
  have q : (m:K)=0 :=
    (mul_eq_zero.mp (k.symm.trans h)).resolve_left (pow_ne_zero i p.nz)
  rw [show m=0 from Subtype.ext q,map_zero]

theorem of_nat (p : Scaling V w x) (k : ℕ) :
    Leads p 0 k k := by
  refine ⟨k,?_,map_natCast _ _⟩
  rw [pow_zero,one_mul]
  exact (map_natCast V.valuationSubring.subtype k).symm

theorem of_int (p : Scaling V w x) (k : ℤ) :
    Leads p 0 k k := by
  refine ⟨k,?_,map_intCast _ _⟩
  rw [pow_zero,one_mul]
  exact (map_intCast V.valuationSubring.subtype k).symm

theorem coord (p : Scaling V w x) (i : Fin n) : Leads p (w i) (x i) (p.head i) :=
  ⟨p.y i,p.eq i,rfl⟩

#print axioms add
#print axioms sub
#print axioms mul
#print axioms advance
#print axioms zero
#print axioms of_nat
#print axioms of_int
#print axioms coord
end Leads

theorem Scaling.lead {z : Fin 13→K} {ω : Fin 13→ℕ} (p : Scaling V ω z)
    (r : List PowerTerm) (j : ℕ) (b : certified r ω j=true) :
    Leads p j (readPoly z r) (readPoly p.head (slice r ω j)) := by
  let A := V.valuationSubring
  let q : A := ⟨p.q,p.small.le⟩
  have k : residue A q=0 := (ground_lift V q).symm.trans (ground_small V p.small)
  refine ⟨reduced q p.y r ω j,?_,?_⟩
  · change _=p.q^j*A.subtype (reduced q p.y r ω j)
    rw [reduced_map]
    exact reduced_scale p.q z (A.subtype ∘ p.y) r ω j p.eq b
  rw [reduced_map,k,reduced_zero _ _ _ _ b]
  rfl

#print axioms Leads
#print axioms Scaling.lead

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Translation by 1/40 at f=1 and by −1/24 at s=1. The latter
translation also replaces c by c−3a/2. The two old exponents are at most
one, so four integer terms suffice for any translated monomial. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace Endpoints

def cost (b : Bool) : ℕ := if b then 40 else 48
def resetB (k : ℤ) (m : PowerTerm) := {m with b:=0,coeff:=k*m.coeff}
def moveC (k : ℤ) (m : PowerTerm) := {m with c:=0,a:=m.a+1,coeff:=k*m.coeff}

def alter (f : Bool) (m : PowerTerm) : List PowerTerm :=
  if f then
    [TCorner.scale 40 m]++(if m.b=1 then [resetB 1 m] else [])
  else
    [TCorner.scale 48 m]++(if m.b=1 then [resetB (-2) m] else [])++
    (if m.c=1 then [moveC 72 m] else [])++
    (if m.b=1 ∧ m.c=1 then [resetB 1 (moveC (-3) m)] else [])

def shift (f : Bool) (p : List PowerTerm) := p.flatMap (alter f)
def admissible (p : List PowerTerm) := p.all fun m=>decide (m.b≤1 ∧ m.c≤1)
def raw (f : Bool) (i : Fin 11) := shift f (powers i)

theorem accepted (i : Fin 11) : admissible (powers i)=true := by
  fin_cases i <;> decide +kernel

theorem fixed_ok (i : Fin 11) : admissible (fixedC (powers i))=true := by
  apply List.all_eq_true.mpr
  intro m h
  exact List.all_eq_true.mp (accepted i) m (List.mem_filter.mp h).1

variable {K : Type} [Field K] [CharZero K]

def translated (f : Bool) (a : K) (z : Fin 11→K) : Fin 13→K :=
  ![a,1,z 0,z 1,z 2,z 3,z 4,z 5,if f then z 6 else z 6-3*a/2,
    z 7,if f then z 8-1/40 else z 8+1/24,z 9,z 10]

theorem alter_value (f : Bool) (a : K) (z : Fin 11→K)
    (m : PowerTerm) (hb : m.b≤1) (hc : m.c≤1) :
    readPoly (translated f a z) (alter f m)=cost f*upto (packed a 1 z) m := by
  have bm : m.b=0 ∨ m.b=1 := by omega
  have cm : m.c=0 ∨ m.c=1 := by omega
  cases f <;> rcases bm with e|e <;> rcases cm with g|g <;>
    norm_num [alter,e,g,cost,readPoly,upto,TCorner.scale,moveC,resetB,translated,packed,pow_succ] <;>
    ring

theorem shift_value (f : Bool) (a : K) (z : Fin 11→K)
    (p : List PowerTerm) (h : admissible p=true) :
    readPoly (translated f a z) (shift f p)=cost f*readPoly (packed a 1 z) p := by
  induction p with
  | nil => simp [shift,readPoly]
  | cons t p ih =>
    rw [admissible,List.all_cons,Bool.and_eq_true,decide_eq_true_eq] at h
    specialize ih h.2
    rw [shift,List.flatMap_cons,TCorner.read_append,alter_value f a z t h.1.1 h.1.2,←shift,ih]
    rw [readPoly,readPoly,List.map_cons,List.sum_cons,mul_add]

theorem raw_value (f : Bool) (a : K) (z : Fin 11→K) (j : Fin 11) :
    readPoly (translated f a z) (raw f j)=cost f*liftRow a 1 z j := by
  rw [raw,shift_value f a z _ (accepted j),packed_eq]

#print axioms cost
#print axioms resetB
#print axioms moveC
#print axioms alter
#print axioms shift
#print axioms admissible
#print axioms raw
#print axioms accepted
#print axioms fixed_ok
#print axioms translated
#print axioms alter_value
#print axioms shift_value
#print axioms raw_value

end Endpoints
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


namespace Endpoints
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    (V : Valuation K Γ) [CharP (ResidueField V.valuationSubring) 31]

theorem number_unit (n : ℕ) (h : ¬31∣n) : V (n:K)=1 := by
  let R := V.valuationSubring
  have nz : residue R (n:R)≠0 := by
    rw [map_natCast]
    exact cast31 h
  have val : V ((n:R):K)=1 := by
    refine le_antisymm (n:R).property (le_of_not_gt fun e=>nz ?_)
    exact (ground_lift V (n:R)).symm.trans (ground_small V e)
  rw [show (n:K)=R.subtype (n:R) from (map_natCast _ _).symm]
  exact val

theorem aligned_s [CharZero K] (b : K) (bound : V b≤1) (xb : ground V b=9) :
    V (b+1/24)<1 := by
  let R := V.valuationSubring
  let t : R := ⟨b,bound⟩
  have e : residue R t=9 := (ground_lift V t).symm.trans xb
  have h31 : (31:ResidueField R)=0 := by simpa using CharP.cast_eq_zero (ResidueField R) 31
  have m : residue R (24*t+1)=0 := by
    rw [map_add,map_mul,map_ofNat,map_one,e]
    linear_combination 7*h31
  have sm := (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff _).mp m)
  have val : V (24:K)=1 := number_unit V 24 (by decide)
  have y : ((24*t+1:R):K)=24*b+1 := by
    change R.subtype (24*t+1)=_
    rw [map_add,map_mul,map_one,map_ofNat]
    rfl
  rw [y] at sm
  rw [show b+1/24=(24*b+1)/24 by ring,map_div₀,val,div_one]
  exact sm

theorem aligned_f [CharZero K] (b : K) (bound : V b≤1) (xb : ground V b=7) :
    V (b-1/40)<1 := by
  let R := V.valuationSubring
  let t : R := ⟨b,bound⟩
  have e : residue R t=7 := (ground_lift V t).symm.trans xb
  have h31 : (31:ResidueField R)=0 := by simpa using CharP.cast_eq_zero (ResidueField R) 31
  have m : residue R (40*t-1)=0 := by
    rw [map_sub,map_mul,map_ofNat,map_one,e]
    linear_combination 9*h31
  have sm := (Valuation.mem_maximalIdeal_iff K V).mp ((residue_eq_zero_iff _).mp m)
  have val : V (40:K)=1 := number_unit V 40 (by decide)
  have y : ((40*t-1:R):K)=40*b-1 := by
    change R.subtype (40*t-1)=_
    rw [map_sub,map_mul,map_one,map_ofNat]
    rfl
  rw [y] at sm
  rw [show b-1/40=(40*b-1)/40 by ring,map_div₀,val,div_one]
  exact sm

theorem aligned_c (a c : K) (ha : V a<1) (hc : V c<1) : V (c-3*a/2)<1 := by
  have n : V (2:K)=1 := number_unit V 2 (by decide)
  have m : V (3:K)=1 := number_unit V 3 (by decide)
  apply V.map_sub_lt hc
  rwa [map_div₀,map_mul,n,m,one_mul,div_one]

#print axioms number_unit
#print axioms aligned_s
#print axioms aligned_f
#print axioms aligned_c
end Endpoints
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
