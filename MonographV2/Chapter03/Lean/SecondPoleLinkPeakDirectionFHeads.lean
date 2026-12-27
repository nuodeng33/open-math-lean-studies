import SecondPoleLinkPeakDirectionShiftBounds

/- The f=1 chart has an additional linear combination of the remainder
rows. The extra factor 40 on this one row clears the constant arising in b. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

def weights : Fin 13→ℕ := ![2,0,1,1,0,2,2,1,0,0,3,4,2]
def order : Fin 11→ℕ := ![4,2,3,2,3,1,2,4,2,3,2]
def idx : Fin 9→Fin 13 := ![0,2,3,5,6,7,10,11,12]
def incA (m : PowerTerm) := {m with a:=m.a+1}
def incB (m : PowerTerm) := {m with b:=m.b+1}

def mix : List PowerTerm :=
  (raw true 7).map (TCorner.scale 40)++
  (raw true 6).map (TCorner.scale 80 ∘ incA)++
  (raw true 5).map (TCorner.scale 2)++
  (raw true 5).map (TCorner.scale 80 ∘ incB)++
  (raw true 4).map (TCorner.scale 40 ∘ incA ∘ incA)++
  (raw true 4).map (TCorner.scale 80 ∘ TCorner.incD)

def code (i : Fin 11) := if i=7 then mix else raw true i
def fixed (i : Fin 11) := shift true (fixedC (powers i))
def slope (i : Fin 11) := shift true (slopeC (powers i))

section
variable {K : Type} [CommRing K]

theorem incA_eval (x : Fin 13→K) (p : List PowerTerm) :
    readPoly x (p.map incA)=x 0*readPoly x p := by
  have m (a : PowerTerm) : upto x (incA a)=x 0*upto x a := by
    simp only [upto,incA,pow_succ]
    ring
  simp only [readPoly,List.map_map,Function.comp_def,m,List.sum_map_mul_left]

theorem incB_eval (x : Fin 13→K) (p : List PowerTerm) :
    readPoly x (p.map incB)=x 10*readPoly x p := by
  have m (a : PowerTerm) : upto x (incB a)=x 10*upto x a := by
    simp only [upto,incB,pow_succ]
    ring
  simp only [readPoly,List.map_map,Function.comp_def,m,List.sum_map_mul_left]

theorem mix_eval (x : Fin 13→K) (h : ∀ i,readPoly x (raw true i)=0) :
    readPoly x mix=0 := by
  simp only [mix,TCorner.read_append,←List.map_map,TCorner.read_scale,incA_eval,incB_eval,
    TCorner.read_incD,h,mul_zero,add_zero]
end

structure Base {K : Type} [Field K] (x : Fin 13→K) : Prop where
  l : x 1=1
  f : x 4=1
  w : x 9=1
  row : ∀ i : Fin 11,i.val<4 → readPoly x (code i)=0

structure FiniteInput {K : Type} [Field K] (x : Fin 13→K) : Prop extends Base x where
  all : ∀ i,readPoly x (code i)=0

structure Poles {K : Type} [Field K] (x : Fin 13→K) (v : K) : Prop extends Base x where
  c : x 8=0
  eq : ∀ i : Fin 11,4 ≤ i.val → v*readPoly x (fixed i)+readPoly x (slope i)=0

variable {K : Type} [Field K] [CharZero K]

theorem finite_input (a : K) (z : Fin 11→K) (f : z 2=1) (w : z 7=1)
    (q : ∀ i,liftRow a 1 z i=0) : FiniteInput (translated true a z) := by
  have h (i : Fin 11) : readPoly (translated true a z) (raw true i)=0 := by
    rw [raw_value,q,mul_zero]
  have k (i : Fin 11) : readPoly (translated true a z) (code i)=0 := by
    unfold code
    split
    · exact mix_eval _ h
    exact h _
  exact ⟨⟨rfl,f,w,fun i _=>k i⟩,k⟩

theorem f_slope (a : K) (z : Fin 11→K) (i : Fin 11) :
    readPoly (translated true a z) (slope i)=40*coefficient a 1 z i := by
  have h : admissible (slopeC (powers i))=true := by
    apply List.all_eq_true.mpr
    intro m hm
    obtain ⟨u,hu,rfl⟩ := List.mem_map.mp hm
    have e : u.b≤1 ∧ u.c≤1 := of_decide_eq_true
      (List.all_eq_true.mp (accepted i) u (List.mem_filter.mp hu).1)
    exact decide_eq_true (show u.b≤1 ∧ 0≤(1:ℕ) from ⟨e.1,by decide⟩)
  rw [slope,shift_value true a z _ h]
  rfl

theorem f_fixed (a : K) (z : Fin 11→K) (i : Fin 11) :
    readPoly (translated true a z) (fixed i)=40*constantPart a 1 z i := by
  rw [fixed,shift_value true a z _ (fixed_ok i)]
  rfl

theorem polar_input (a : K) (z : Fin 11→K) (f : z 2=1) (w : z 7=1)
    (q : ∀ i,liftRow a 1 z i=0) (nz : z 6≠0) :
    Poles (translated true a (clearVec 1 0 z)) (z 6)⁻¹ := by
  refine ⟨⟨rfl,f,w,?_⟩,zero_mul _,?_⟩
  · intro i hi
    have ne : i≠7 := by omega
    have g := q i
    have c : clearVec 1 0 (clearVec 1 0 z)=clearVec 1 0 z := by
      funext j
      fin_cases j <;> simp [clearVec]
    rw [separated,plainC _ _ _ i hi,mul_zero,add_zero] at g
    rw [code,ite_eq_right ne,raw_value,separated,c,plainC _ _ _ i hi,mul_zero,add_zero,g,mul_zero]
  intro i _
  rw [f_fixed,f_slope]
  have g := q i
  rw [separated] at g
  apply mul_left_cancel₀ nz
  rw [mul_add,←mul_assoc,mul_inv_cancel₀ nz,one_mul,mul_zero]
  linear_combination 40*g

#print axioms weights
#print axioms order
#print axioms idx
#print axioms incA
#print axioms incB
#print axioms mix
#print axioms code
#print axioms fixed
#print axioms slope
#print axioms incA_eval
#print axioms incB_eval
#print axioms mix_eval
#print axioms finite_input
#print axioms f_slope
#print axioms f_fixed
#print axioms polar_input
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Choose the first one in the order used by the finite archive. The
four complementary coordinates have zero weight and need only be integral. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

open MultiplicationBudget.BReflection.Balanced (ground_one)

def selectW : Fin 9→ℕ := weights ∘ idx
theorem selectW_pos (i : Fin 9) : 0<selectW i := by fin_cases i <;> decide

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K}

structure Bound (V : Valuation K Γ) (x : Fin 13→K) : Prop where
  nz : x 0≠0
  all : ∀ i,V (x i)≤1
  sm : ∀ i,V (x (idx i))<1

theorem Bound.scale [IsAlgClosed K] (t : Bound V x) :
    ∃ p : Scaling V weights x,∃ k : Fin 9,p.head (idx k)=1 ∧
      ∀ j,j<k → p.head (idx j)=0 := by
  let u := x ∘ idx
  obtain ⟨k,hk,hgt,prior⟩ := positive_weight_max_first selectW selectW_pos (fun i=>V (u i))
    ⟨0,(map_ne_zero V).mpr t.nz⟩
  obtain ⟨q,qk⟩ := IsAlgClosed.exists_pow_nat_eq (u k) (selectW_pos k)
  have nz : q≠0 := by
    intro he
    rw [he,zero_pow (selectW_pos k).ne'] at qk
    exact (map_ne_zero V).mp hk qk.symm
  have vp : 0<V q := V.pos_iff.mpr nz
  have small : V q<1 := by
    by_contra! e
    have h : 1≤V (u k) := by rw [←qk,map_pow];exact one_le_pow₀ e
    exact (t.sm k).not_ge h
  have main (i : Fin 9) : V (u i)≤V q^selectW i := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (selectW_pos k).ne').mp
    have h := hgt i
    rw [←qk,map_pow] at h
    simpa only [←pow_mul,Nat.mul_comm] using h
  have allb (i : Fin 13) : V (x i)≤V q^weights i := by
    fin_cases i
    · exact main 0
    · change V (x 1)≤V q^0;rw [pow_zero];exact t.all 1
    · exact main 1
    · exact main 2
    · change V (x 4)≤V q^0;rw [pow_zero];exact t.all 4
    · exact main 3
    · exact main 4
    · exact main 5
    · change V (x 8)≤V q^0;rw [pow_zero];exact t.all 8
    · change V (x 9)≤V q^0;rw [pow_zero];exact t.all 9
    · exact main 6
    · exact main 7
    · exact main 8
  let y (i : Fin 13) : V.valuationSubring := ⟨x i/q^weights i,by
    change V (x i/q^weights i)≤1
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos vp _)]
    exact allb i⟩
  have h (i : Fin 13) : x i=q^weights i*(y i:K) := by
    change x i=q^weights i*(x i/q^weights i)
    field_simp
  have one : y (idx k)=1 := by
    apply Subtype.ext
    change u k/q^selectW k=1
    rw [←qk,div_self (pow_ne_zero _ nz)]
  let p : Scaling V weights x := ⟨q,nz,small,y,h,idx k,selectW_pos k,one⟩
  refine ⟨p,k,?_,?_⟩
  · change residue V.valuationSubring (y (idx k))=1
    rw [one,map_one]
  intro j hj
  refine (ground_lift V (y (idx j))).symm.trans (ground_small V ?_)
  change V (u j/q^selectW j)<1
  rw [map_div₀,map_pow,div_lt_one₀ (pow_pos vp _)]
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (selectW_pos k).ne').mp
  have a := prior j hj
  rw [←qk,map_pow] at a
  simpa only [←pow_mul,Nat.mul_comm] using a

#print axioms selectW
#print axioms selectW_pos
#print axioms Bound.scale
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- In the f chart only four translated rows have terms below their
assigned weight. In all four cases the lower terms cancel using the three
exact unit coordinates. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)

open Endpoints
namespace FCorner

open MultiplicationBudget.BReflection.Balanced (ground_one)
variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {x : Fin 13→K} {V : Valuation K Γ}
theorem Base.low2 (h : Base x) :
    readPoly x (TCorner.low (code 2) weights (order 2))=0 := by
  have q : TCorner.low (code 2) weights (order 2)=[⟨-4320,0,0,0,0,2,0,0,0,0,1,0,0,0⟩,
    ⟨4320,0,1,0,0,2,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
  rw [h.l,h.f,h.w]
  ring
#print axioms Base.low2

theorem Base.low4 (h : Base x) :
    readPoly x (TCorner.low (code 4) weights (order 4))=0 := by
  have q : TCorner.low (code 4) weights (order 4)=[⟨480,0,0,0,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨-480,0,1,0,0,3,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
  rw [h.l,h.f,h.w]
  ring
#print axioms Base.low4

theorem Base.low7 (h : Base x) :
    readPoly x (TCorner.low (code 7) weights (order 7))=0 := by
  have q : TCorner.low (code 7) weights (order 7)=[⟨115200,0,0,1,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨172800,0,0,0,0,2,0,0,1,0,1,0,0,0⟩,
    ⟨-76800,0,1,1,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-103680,0,1,0,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨-414720,0,0,0,0,0,0,0,1,1,0,0,0,0⟩,
    ⟨-38400,0,1,1,0,3,0,0,0,0,0,0,0,0⟩,
    ⟨-69120,0,1,0,0,2,0,0,1,0,0,0,0,0⟩,
    ⟨414720,0,0,0,0,0,0,0,1,1,0,0,0,0⟩,
    ⟨38400,0,0,1,0,3,0,0,0,0,1,0,0,0⟩,
    ⟨-38400,0,1,1,0,3,0,0,0,0,0,0,0,0⟩] := by decide +kernel
  rw [q]
  simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
  rw [h.l,h.f,h.w]
  ring
#print axioms Base.low7

theorem Base.low9 (h : Base x) :
    readPoly x (TCorner.low (code 9) weights (order 9))=0 := by
  have q : TCorner.low (code 9) weights (order 9)=[⟨-160,0,1,0,0,4,0,0,0,0,1,0,0,0⟩,
    ⟨4320,0,0,0,0,2,0,0,0,1,1,0,0,0⟩,
    ⟨160,0,2,0,0,4,0,0,0,0,0,0,0,0⟩,
    ⟨-4320,0,1,0,0,2,0,0,0,1,0,0,0,0⟩] := by decide +kernel
  rw [q]
  simp only [readPoly,List.map_cons,List.map_nil,List.sum_cons,List.sum_nil,upto]
  rw [h.l,h.f,h.w]
  ring
#print axioms Base.low9

theorem Base.low (h : Base x) (i : Fin 11) :
    readPoly x (TCorner.low (code i) weights (order i))=0 := by
  fin_cases i
  · change readPoly x (TCorner.low (code 0) weights (order 0))=0
    rw [show TCorner.low (code 0) weights (order 0)=[] by decide +kernel]
    rfl
  · change readPoly x (TCorner.low (code 1) weights (order 1))=0
    rw [show TCorner.low (code 1) weights (order 1)=[] by decide +kernel]
    rfl
  · exact h.low2
  · change readPoly x (TCorner.low (code 3) weights (order 3))=0
    rw [show TCorner.low (code 3) weights (order 3)=[] by decide +kernel]
    rfl
  · exact h.low4
  · change readPoly x (TCorner.low (code 5) weights (order 5))=0
    rw [show TCorner.low (code 5) weights (order 5)=[] by decide +kernel]
    rfl
  · change readPoly x (TCorner.low (code 6) weights (order 6))=0
    rw [show TCorner.low (code 6) weights (order 6)=[] by decide +kernel]
    rfl
  · exact h.low7
  · change readPoly x (TCorner.low (code 8) weights (order 8))=0
    rw [show TCorner.low (code 8) weights (order 8)=[] by decide +kernel]
    rfl
  · exact h.low9
  · change readPoly x (TCorner.low (code 10) weights (order 10))=0
    rw [show TCorner.low (code 10) weights (order 10)=[] by decide +kernel]
    rfl

theorem read_initial (t : Scaling V weights x) {p : List PowerTerm} {d : ℕ}
    (low : readPoly x (TCorner.low p weights d)=0) :
    Leads t d (readPoly x p) (readPoly t.head (slice p weights d)) := by
  have h : certified (TCorner.high p weights d) weights d=true := by
    apply List.all_eq_true.mpr
    intro m hm
    exact (List.mem_filter.mp hm).2
  have a := t.lead _ _ h
  have s : slice (TCorner.high p weights d) weights d=slice p weights d := by
    unfold TCorner.high slice
    rw [List.filter_filter]
    apply List.filter_congr
    intro m _
    by_cases e : mass weights m=d
    · simp [e]
    simp [e]
  rw [s] at a
  rw [TCorner.read_partition x p weights d,low,zero_add]
  exact a

theorem Base.leading (h : Base x) (t : Scaling V weights x) (i : Fin 11) :
    Leads t (order i) (readPoly x (code i))
      (readPoly t.head (slice (code i) weights (order i))) :=
  read_initial t (h.low i)

def project (i : Fin 11) (m : PowerTerm) : Term :=
  ⟨(if i=7 then 18 else 7)*m.coeff,![m.a,m.d,m.x,m.t,m.u,m.c,m.s,m.b,m.g,m.r,0]⟩

def pack (y : Fin 13→K) : Fin 11→K :=
  ![y 0,y 2,y 3,y 5,y 6,y 8,y 7,y 10,y 11,y 12,0]

def landed (i : Fin 11) := (slice (code i) weights (order i)).map (project i)

theorem project_eval (x : Fin 13→K) (l : x 1=1) (f : x 4=1) (w : x 9=1)
    (i : Fin 11) (m : PowerTerm) :
    termEval (pack x) (project i m)=((if i=7 then 18 else 7 : ℤ):K)*upto x m := by
  rw [Balanced.termEval_explicit]
  change (((if i=7 then 18 else 7)*m.coeff:ℤ):K)*x 0^m.a*x 2^m.d*x 3^m.x*x 5^m.t*
    x 6^m.u*x 8^m.c*x 7^m.s*x 10^m.b*x 11^m.g*x 12^m.r*0^0=_
  rw [Int.cast_mul,upto,l,f,w]
  ring

theorem FiniteInput.gives (h : FiniteInput x) (t : Scaling V weights x) (i : Fin 11) :
    evalTerms (landed i) (pack t.head)=0 := by
  have a : t.head 1=1 := by rw [t.zero_weight 1 rfl,h.l,ground_one]
  have b : t.head 4=1 := by rw [t.zero_weight 4 rfl,h.f,ground_one]
  have c : t.head 9=1 := by rw [t.zero_weight 9 rfl,h.w,ground_one]
  have v := (h.toBase.leading t i).zero (h.all i)
  simp only [landed,evalTerms,List.map_map,Function.comp_def,project_eval _ a b c,List.sum_map_mul_left]
  unfold readPoly at v
  rw [v,mul_zero]

#print axioms Base.low
#print axioms read_initial
#print axioms Base.leading
#print axioms project
#print axioms pack
#print axioms landed
#print axioms project_eval
#print axioms FiniteInput.gives
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
