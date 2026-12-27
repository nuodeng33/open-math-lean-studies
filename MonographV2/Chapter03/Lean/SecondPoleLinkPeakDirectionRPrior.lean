import SecondPoleLinkPeakDirectionRowAgreement
import SecondPoleLinkPeakDirectionWeights
import SecondPoleLinkPeakDirectionRequirements
import BReflection.TransferCerts.Batch06
import BReflection.TransferCerts.Batch03
import BReflection.TransferCerts.Batch07
import BReflection.TransferCerts.Batch13
import BReflection.TransferCerts.Batch04

/- The first weighted reduction at x=r=1. Only six coordinates enter the
seven initial forms. The unused u slot is retained in the archived order. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


def roughWt : Fin 13→ℕ := ![0,1,1,0,1,2,0,2,3,1,1,1,0]
def roughDegree : Fin 7→ℕ := ![2,5,3,3,6,4,4]
def tailRow (i : Fin 7) : Fin 11 := ⟨i.val+4,by omega⟩

def roughTerms (i : Fin 7) := slice (powers (tailRow i)) roughWt (roughDegree i)

def roughData (m : PowerTerm) := decide (m.u=0 ∧ m.w=0 ∧ m.b=0 ∧ m.g=0)
def roughCut (m : PowerTerm) : Term :=
  ⟨m.coeff,![m.l,m.d,m.f,m.t,0,m.c,m.s,0,0,0,0]⟩

def roughRow (i : Fin 7) := (roughTerms i).map roughCut

def roughExtra : List Term :=
  [⟨10368,![1,0,0,0,0,0,1,0,0,0,0]⟩]
def roughMore : List Term :=
  [⟨5184,![1,0,0,0,0,0,1,0,0,0,0]⟩,⟨10368,![0,1,0,0,0,0,1,0,0,0,0]⟩]

def roughFinal (i : Fin 7) :=
  if i=2 then roughRow 2++roughExtra else if i=3 then
    roughRow 3++roughRow 2++roughRow 2++roughMore else roughRow i

theorem roughData_ok (i : Fin 7) : (roughTerms i).all roughData=true ∧
    certified (powers (tailRow i)) roughWt (roughDegree i)=true := by
  fin_cases i <;> decide +kernel

section
variable {K : Type} [CommRing K]
def roughVars (x : Fin 13→K) : Fin 11→K :=
  ![x 1,x 2,x 4,x 5,0,x 8,x 7,0,0,0,0]

theorem rough_cut (x : Fin 13→K) (a : x 0=1) (b : x 3=1) (r : x 12=1)
    (i : Fin 7) : evalTerms (roughRow i) (roughVars x)=readPoly x (roughTerms i) := by
  unfold evalTerms roughRow readPoly
  rw [List.map_map]
  congr 1
  apply List.map_congr_left
  intro m hm
  obtain ⟨u,w,d,g⟩ := (show m.u=0 ∧ m.w=0 ∧ m.b=0 ∧ m.g=0 from
    of_decide_eq_true (List.all_eq_true.mp (roughData_ok i).1 m hm))
  rw [Function.comp_apply,Balanced.termEval_explicit]
  change (m.coeff:K)*x 1^m.l*x 2^m.d*x 4^m.f*x 5^m.t*0^0*x 8^m.c*x 7^m.s*
    0^0*0^0*0^0*0^0=_
  simp only [upto,a,b,r,u,w,d,g,one_pow,pow_zero,mul_one,one_mul]
  ring

theorem rough_term4 (x : Fin 13→K) (r : x 12=1) :
    readPoly x (roughTerms 0)=5184*x 7 := by
  have h : roughTerms 0=[⟨5184,0,0,0,0,0,0,0,1,0,0,0,0,1⟩] := by decide +kernel
  rw [h]
  norm_num [readPoly,upto,r]

theorem rough_final (x : Fin 13→K) (a : x 0=1) (b : x 3=1) (r : x 12=1)
    (e : ∀ i,readPoly x (roughTerms i)=0) (i : Fin 7) :
    evalTerms (roughFinal i) (roughVars x)=0 := by
  have small := e 0
  rw [rough_term4 x r] at small
  have zero (j : Fin 7) : evalTerms (roughRow j) (roughVars x)=0 :=
    (rough_cut x a b r j).trans (e j)
  have extra : evalTerms roughExtra (roughVars x)=0 := by
    norm_num [evalTerms,roughExtra,Balanced.termEval_explicit,roughVars]
    linear_combination 2*x 1*small
  have more : evalTerms roughMore (roughVars x)=0 := by
    norm_num [evalTerms,roughMore,Balanced.termEval_explicit,roughVars]
    linear_combination (x 1+2*x 2)*small
  have app (p q : List Term) :
      evalTerms (p++q) (roughVars x)=evalTerms p (roughVars x)+evalTerms q (roughVars x) := by
    simp [evalTerms]
  unfold roughFinal
  split
  · rw [app,zero,extra,add_zero]
  split
  · rw [app,app,app,zero,zero,more,add_zero,add_zero,add_zero]
  exact zero i

end

theorem rough_reduction {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K} (p : Scaling V roughWt x)
    (a : ground V (x 0)=1) (b : ground V (x 3)=1) (r : ground V (x 12)=1)
    (h : ∀ j : Fin 11,4 ≤ j.val → readPoly x (powers j)=0) :
    ∀ i,evalTerms (roughFinal i) (roughVars p.head)=0 := by
  apply rough_final _ ((p.zero_weight 0 rfl).trans a) ((p.zero_weight 3 rfl).trans b)
    ((p.zero_weight 12 rfl).trans r)
  intro i
  exact p.read _ _ (roughData_ok i).2 (h _ (by unfold tailRow;simp))

#print axioms roughWt
#print axioms roughDegree
#print axioms tailRow
#print axioms roughTerms
#print axioms roughData
#print axioms roughCut
#print axioms roughRow
#print axioms roughExtra
#print axioms roughMore
#print axioms roughFinal
#print axioms roughData_ok
#print axioms roughVars
#print axioms rough_cut
#print axioms rough_term4
#print axioms rough_final
#print axioms rough_reduction

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- The archived systems 206–210 have exactly six variables each. A
nonzero normalized value in any of the five indicated positions would
produce a common root of the seven original system equations. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


def roughList : List (Fin 7) := [0,1,2,3,4,5,6]
def roughCheck (slot : Fin 11→Fin 8) (fuel : ℕ) (ps : List ℕ) :=
  roughList.all (fun i=>Balanced.digitCheck slot (roughFinal i)) &&
    decide ((roughList.map fun i=>Balanced.packedRow slot (roughFinal i))=
      ps.map (fun u=>Ninth.scaledArchive (unpackSPoly fuel u)))

variable {K : Type} [Field K] [CharP K 31] {x : Fin 13→K}

theorem rough_contra {slot : Fin 11→Fin 8} {fuel : ℕ} {ps : List ℕ}
    (check : roughCheck slot fuel ps=true)
    (bad : Pending.excludes 6 fuel ps) (z : ℕ→K)
    (matchUp : Ninth.chartVal (n:=6) z ∘ slot=roughVars x)
    (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0) : False := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  simp only [roughCheck,Bool.and_eq_true,decide_eq_true_eq] at check
  apply bad z
  intro u hu
  have a := List.mem_map_of_mem (f:=fun v=>Ninth.scaledArchive (unpackSPoly fuel v)) hu
  rw [←check.2] at a
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp a
  apply Balanced.packed_archive_zero slot (roughFinal i) _ _ (List.all_eq_true.mp check.1 i hi) eq
  rw [matchUp,h]

#print axioms roughList
#print axioms roughCheck
#print axioms rough_contra

theorem no_r0a (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0)
    (p : x 1=1) : False := by
  let z : ℕ→K := fun j=>match j with
    | 0 => x 2
    | 1 => x 4
    | 2 => x 5
    | 3 => 0
    | 4 => x 8
    | 5 => x 7
    | _ => 0
  apply rough_contra (slot:=![1,2,3,4,5,6,7,0,0,0,0]) (fuel:=70)
    (ps:=TransferCerts.sys206_reflection_tenth_complete_r0a_orig) (compare_individually (n:=6) (p:=roughList) (slot:=![1,2,3,4,5,6,7,0,0,0,0]) (f:=70) (z:=TransferCerts.sys206_reflection_tenth_complete_r0a_orig) roughFinal (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys206_reflection_tenth_complete_r0a_unit_ideal) z _ h
  funext j
  fin_cases j
  · exact p.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms no_r0a

theorem no_r0c (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0)
    (p : x 8=1) : False := by
  let z : ℕ→K := fun j=>match j with
    | 0 => x 1
    | 1 => x 2
    | 2 => x 4
    | 3 => x 5
    | 4 => 0
    | 5 => x 7
    | _ => 0
  apply rough_contra (slot:=![2,3,4,5,6,1,7,0,0,0,0]) (fuel:=85)
    (ps:=TransferCerts.sys207_reflection_tenth_complete_r0c_orig) (compare_individually (n:=6) (p:=roughList) (slot:=![2,3,4,5,6,1,7,0,0,0,0]) (f:=85) (z:=TransferCerts.sys207_reflection_tenth_complete_r0c_orig) roughFinal (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys207_reflection_tenth_complete_r0c_unit_ideal) z _ h
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms no_r0c

theorem no_r0d (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0)
    (p : x 2=1) : False := by
  let z : ℕ→K := fun j=>match j with
    | 0 => x 1
    | 1 => x 4
    | 2 => x 5
    | 3 => 0
    | 4 => x 8
    | 5 => x 7
    | _ => 0
  apply rough_contra (slot:=![2,1,3,4,5,6,7,0,0,0,0]) (fuel:=70)
    (ps:=TransferCerts.sys208_reflection_tenth_complete_r0d_orig) (compare_individually (n:=6) (p:=roughList) (slot:=![2,1,3,4,5,6,7,0,0,0,0]) (f:=70) (z:=TransferCerts.sys208_reflection_tenth_complete_r0d_orig) roughFinal (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys208_reflection_tenth_complete_r0d_unit_ideal) z _ h
  funext j
  fin_cases j
  · rfl
  · exact p.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms no_r0d

theorem no_r0s (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0)
    (p : x 7=1) : False := by
  let z : ℕ→K := fun j=>match j with
    | 0 => x 1
    | 1 => x 2
    | 2 => x 4
    | 3 => x 5
    | 4 => 0
    | 5 => x 8
    | _ => 0
  apply rough_contra (slot:=![2,3,4,5,6,7,1,0,0,0,0]) (fuel:=70)
    (ps:=TransferCerts.sys209_reflection_tenth_complete_r0s_orig) (compare_individually (n:=6) (p:=roughList) (slot:=![2,3,4,5,6,7,1,0,0,0,0]) (f:=70) (z:=TransferCerts.sys209_reflection_tenth_complete_r0s_orig) roughFinal (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys209_reflection_tenth_complete_r0s_unit_ideal) z _ h
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · exact p.symm
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms no_r0s

theorem no_r0t (h : ∀ i,evalTerms (roughFinal i) (roughVars x)=0)
    (p : x 5=1) : False := by
  let z : ℕ→K := fun j=>match j with
    | 0 => x 1
    | 1 => x 2
    | 2 => x 4
    | 3 => 0
    | 4 => x 8
    | 5 => x 7
    | _ => 0
  apply rough_contra (slot:=![2,3,4,1,5,6,7,0,0,0,0]) (fuel:=70)
    (ps:=TransferCerts.sys210_reflection_tenth_complete_r0t_orig) (compare_individually (n:=6) (p:=roughList) (slot:=![2,3,4,1,5,6,7,0,0,0,0]) (f:=70) (z:=TransferCerts.sys210_reflection_tenth_complete_r0t_orig) roughFinal (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel))
    (Pending.from_unit TransferCerts.sys210_reflection_tenth_complete_r0t_unit_ideal) z _ h
  funext j
  fin_cases j
  · rfl
  · rfl
  · rfl
  · exact p.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms no_r0t

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31


/- Priority matters only for the first scale. The last eligible position
is f. If this position wins then all five other scaled inputs are small. -/
namespace MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
open MultiplicationBudget.BReflection MF25.ReflectionSixthPacket.RatJet
open MultiplicationBudget.BReflection.Balanced (Term Codes evalTerms termEval decode key_prod)
noncomputable section
set_option maxHeartbeats 30000000
set_option maxRecDepth 65000

open IsLocalRing
open MultiplicationBudget.BReflection.Balanced (ground ground_lift ground_small)


open MultiplicationBudget.BReflection.Balanced (ground_one ground_ne)

def eligible : Fin 6→Fin 13 := ![1,2,5,8,7,4]

variable {K Γ : Type} [Field K] [LinearOrderedCommGroupWithZero Γ]
    {V : Valuation K Γ} {x : Fin 13→K}

structure Early (V : Valuation K Γ) (x : Fin 13→K) : Prop where
  center : ∀ i,V (x (eligible i))<1
  f : x 4≠0
  a : x 0=1
  one : x 3=1
  r : x 12=1
  u : x 6=0
  w : V (x 9)=V (x 4)
  b : V (x 10)≤V (x 4)
  g : V (x 11)≤V (x 4)
  eq : ∀ j : Fin 11,4 ≤ j.val → readPoly x (powers j)=0

theorem Early.normalize [IsAlgClosed K] (t : Early V x) :
    ∃ p : Scaling V roughWt x,∃ k : Fin 6,p.y (eligible k)=1 ∧
      ∀ j,j<k → V (p.y (eligible j):K)<1 := by
  let w := roughWt ∘ eligible
  let u := x ∘ eligible
  have wt (i : Fin 6) : 0<w i := by fin_cases i <;> decide
  obtain ⟨k,hk,hgt,prior⟩ := positive_weight_max_first w wt (fun i=>V (u i))
    ⟨5,(map_ne_zero V).mpr t.f⟩
  obtain ⟨q,qk⟩ := IsAlgClosed.exists_pow_nat_eq (u k) (wt k)
  have nz : q≠0 := by
    intro he
    rw [he,zero_pow (wt k).ne'] at qk
    exact (map_ne_zero V).mp hk qk.symm
  have vp : 0<V q := V.pos_iff.mpr nz
  have small : V q<1 := by
    by_contra! e
    have h : 1≤V (u k) := by rw [←qk,map_pow];exact one_le_pow₀ e
    exact (t.center k).not_ge h
  have main (i : Fin 6) : V (u i)≤V q^w i := by
    apply (pow_le_pow_iff_left₀ zero_le zero_le (wt k).ne').mp
    have h := hgt i
    rw [←qk,map_pow] at h
    simpa only [←pow_mul,Nat.mul_comm] using h
  have allb (i : Fin 13) : V (x i)≤V q^roughWt i := by
    fin_cases i
    · change V (x 0)≤V q^0;rw [t.a,map_one,pow_zero]
    · exact main 0
    · exact main 1
    · change V (x 3)≤V q^0;rw [t.one,map_one,pow_zero]
    · exact main 5
    · exact main 2
    · change V (x 6)≤V q^0;rw [t.u,map_zero];exact zero_le
    · exact main 4
    · exact main 3
    · exact t.w.trans_le (main 5)
    · exact t.b.trans (main 5)
    · exact t.g.trans (main 5)
    change V (x 12)≤V q^0;rw [t.r,map_one,pow_zero]
  let y (i : Fin 13) : V.valuationSubring := ⟨x i/q^roughWt i,by
    change V (x i/q^roughWt i)≤1
    rw [map_div₀,map_pow,div_le_one₀ (pow_pos vp _)]
    exact allb i⟩
  have h (i : Fin 13) : x i=q^roughWt i*(y i:K) := by
    change x i=q^roughWt i*(x i/q^roughWt i)
    field_simp
  have one : y (eligible k)=1 := by
    apply Subtype.ext
    change u k/q^w k=1
    rw [←qk,div_self (pow_ne_zero _ nz)]
  refine ⟨⟨q,nz,small,y,h,eligible k,wt k,one⟩,k,one,?_⟩
  intro j hj
  change V (u j/q^w j)<1
  rw [map_div₀,map_pow,div_lt_one₀ (pow_pos vp _)]
  apply (pow_lt_pow_iff_left₀ zero_le zero_le (wt k).ne').mp
  have a := prior j hj
  rw [←qk,map_pow] at a
  simpa only [←pow_mul,Nat.mul_comm] using a

theorem Early.forced [IsAlgClosed K] [CharP (ResidueField V.valuationSubring) 31]
    (t : Early V x) : ∃ p : Scaling V roughWt x,
      p.y 4=1 ∧ V (p.y 9:K)=1 ∧ ∀ j : Fin 6,j<5 → V (p.y (eligible j):K)<1 := by
  obtain ⟨p,k,one,prior⟩ := t.normalize
  have h := rough_reduction p
    (by rw [t.a,ground_one]) (by rw [t.one,ground_one]) (by rw [t.r,ground_one]) t.eq
  have fixed : p.head (eligible k)=1 := by rw [Scaling.head,Function.comp_apply,one,map_one]
  fin_cases k
  · exact (no_r0a h fixed).elim
  · exact (no_r0d h fixed).elim
  · exact (no_r0t h fixed).elim
  · exact (no_r0c h fixed).elim
  · exact (no_r0s h fixed).elim
  have u : p.y 4=1 := one
  refine ⟨p,u,?_,prior⟩
  have w := t.w
  rw [p.eq 9,p.eq 4,u,show ((1:V.valuationSubring):K)=1 from rfl,
    show roughWt 9=1 by rfl,show roughWt 4=1 by rfl,pow_one,mul_one,map_mul] at w
  exact mul_left_cancel₀ ((map_ne_zero V).mpr p.nz) (w.trans (mul_one _).symm)

#print axioms eligible
#print axioms Early.normalize
#print axioms Early.forced

end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
