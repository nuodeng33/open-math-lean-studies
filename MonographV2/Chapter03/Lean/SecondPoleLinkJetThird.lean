import SecondPoleLinkJetHeads
import SecondPoleLinkJetCert
import SecondFiniteLostProjectionRows

set_option synthInstance.maxSize 1024
set_option synthInstance.maxHeartbeats 180000

local instance secondPoleJetThirdTriple (R : Type) [CommRing R] : CommRing (DualNumber (DualNumber (DualNumber R))) :=
  MultiplicationBudget.BReflection.Semilinear.SecondPole.dualStepRing (DualNumber (DualNumber R))

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetVisible (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [Field E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)

open MultiplicationBudget.BReflection.QuarterRank

def constantTrack (j : ℕ) := decide (j=4 ∨ j=6 ∨ j=7 ∨ j=8 ∨ j=9 ∨ j=20)

def fixedKey : ℕ→ℕ→ℕ→Bool
  | 0,_,_ => true
  | n+1,i,m => (!constantTrack i || m%64==0) && fixedKey n (i+1) (m/64)

omit [Algebra ℚ E] in
theorem const_key (x y : ℕ→E) (hxy : ∀ j, constantTrack j=false → x j=y j) :
    ∀ n i m, fixedKey n i m=true → evalMKey x n i m=evalMKey y n i m
  | 0,_,_,_ => rfl
  | n+1,i,m,h => by
    rw [fixedKey,Bool.and_eq_true] at h
    rw [evalMKey,evalMKey,const_key x y hxy n _ _ h.2]
    by_cases hi : constantTrack i=false
    · rw [hxy _ hi]
    have hm : m%64=0 := by
      have hr := h.1
      cases ht : constantTrack i with
      | false => exact (hi ht).elim
      | true => simpa [ht] using hr
    rw [hm,pow_zero,pow_zero]

theorem const_eval (x y : ℕ→E) (hxy : ∀ j, constantTrack j=false → x j=y j) :
    ∀ r : RP, r.all (fun a => fixedKey 41 0 a.1)=true → evalR 41 x r=evalR 41 y r
  | [],_ => rfl
  | (m,c)::r,h => by
    rw [List.all_cons,Bool.and_eq_true] at h
    rw [evalR,evalR,const_key x y hxy _ _ _ h.1,const_eval x y hxy r h.2]

theorem const_agree (y : Fin 31→E) (u : Fin 10→E) (x d a b : E) :
    ∀ j, constantTrack j=false →
    biChartAssignment y ![u 0,u 1,u 2,u 3,u 4,u 5,1,0,0,0] x d j=
      biChartAssignment y u a b j := by
  apply chartByIndex
  all_goals first | exact (fun _=>rfl) | exact (fun _ _=>rfl) | (intro h; exfalso; revert h; decide)

theorem jet_heads_same (y : Fin 31→E) (u : Fin 10→E) (x d a b : E)
    (hh : ConstantHeads (biChartAssignment y ![u 0,u 1,u 2,u 3,u 4,u 5,1,0,0,0] x d)) :
    ConstantHeads (biChartAssignment y u a b) := by
  have h := const_eval _ _ (const_agree y u x d a b)
  exact ⟨(h chartPacked004Value0 (by decide +kernel)).symm.trans hh.1,
    (h chartPacked044Value677 (by decide +kernel)).symm.trans hh.2.1,
    (h chartPacked044Value678 (by decide +kernel)).symm.trans hh.2.2.1,
    (h chartPacked044Value679 (by decide +kernel)).symm.trans hh.2.2.2⟩

def JetFourth (z : ℕ→E) : Prop := ConstantHeads z ∧ ∀ i : Fin 7, evalR 41 z (jet_tangent_rp i)=0
def JetThird (z : ℕ→E) : Prop :=
  ConstantHeads z ∧ evalR 41 z biProjectedRow2=0 ∧ evalR 41 z biProjectedRow1=0 ∧
  evalR 41 z chartPacked044Value680=0 ∧ evalR 41 z chartPacked044Value681=0 ∧
  evalR 41 z chartPacked044Value682=0

theorem jet_fourth_result {I : Type} [CommRing I] (ρ : I →+* E) (y : Fin 31→I)
    (u : Fin 10→I) (x d h : I) (hh : ρ h=1)
    (hd : ConstantHeads (biChartAssignment (ρ ∘ y) (ρ ∘ u) (ρ x) (ρ d)))
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (frozen ρ (y j))))
        (pairedLine (finiteLowRowJet (frozen ρ ∘ u)) (epsilonLine ρ)
          (finiteJetMonomial 0 (frozen ρ x)) (finiteJetMonomial 0 (frozen ρ d)))
        (epsilonLine ρ*finiteJetMonomial 0 (frozen ρ h))).coeff (finiteLowDegree i))=0) :
    JetFourth (biChartAssignment (ρ ∘ y) (ρ ∘ u) (ρ x) (ρ d)) := by
  refine ⟨hd,fun i => ?_⟩
  rw [jet_tangent_eval,←hh]
  exact jet_tangent_residue ρ y u x d h hz i

#print axioms constantTrack
#print axioms fixedKey
#print axioms const_key
#print axioms const_eval
#print axioms const_agree
#print axioms jet_heads_same
#print axioms JetFourth
#print axioms JetThird
#print axioms jet_fourth_result
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole

namespace MultiplicationBudget.BReflection.Semilinear.SecondPole
open Polynomial MultiplicationBudget.BRowBridge MultiplicationBudget.OrderedB MultiplicationBudget.StagesB
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

open MF25.ReflectionSixthPacket.RatJet MultiplicationBudget.BReflection.TransferBase64
local instance localRatJetThird (T : Type) [CommRing T] [Algebra ℚ T] : Algebra ℚ (DualNumber T) :=
  secondDualRatAlgebra T


variable {E : Type} [Field E] [Algebra ℚ E]
local notation "D" => DualNumber (DualNumber E)


theorem jet_lost_tangent (z : ℕ→E) (hs : z 8=0) (hr : z 9=0)
    (hH : evalR 41 z biProjectedRow2=0) (i : Fin 7) :
    jetLowValue z 0 (jetLowRP i)=0 := by
  let r := pickLayer 1 1 0 (jetLowRP i)
  have e : jetDrop 8 (jetDrop 9 r)=[] := by
    unfold r
    fin_cases i <;> decide +kernel
  have h : evalR 41 z r=0 := by
    have h₁ := jet_drop_mul z z 1 9 (by decide) r (by rw [hr,mul_zero]) (fun _ _ => rfl)
    have h₂ := jet_drop_mul z z 1 8 (by decide) (jetDrop 9 r)
      (by rw [hs,mul_zero]) (fun _ _ => rfl)
    rw [one_mul,e,evalR,mul_zero] at h₂
    rwa [one_mul,one_mul,h₂] at h₁
  unfold jetLowValue
  rw [zero_mul,hH,mul_zero,zero_mul,zero_add,add_zero]
  exact h

theorem jet_zero_tail (y : Fin 31→E) (u : Fin 10→E) (d : E) (r : RP) :
    jetTail (biChartAssignment y u 1 d) r=evalR 41 (biChartAssignment y u 0 d) r := by
  let z := biChartAssignment y u 1 d
  have h := jet_drop_mul (biChartAssignment y u 0 d) z 1 4 (by decide) r (mul_zero _) (by
    apply chartByIndex
    all_goals first | exact (fun h=>False.elim (h rfl)) | exact (fun _=>rfl) | exact (fun _ _=>rfl))
  rw [one_mul,one_mul] at h
  change jetTail z r=_
  rw [jetTail,show z 4=1 from rfl,sub_self,zero_mul,zero_add,h]

theorem jet_third_small (y : Fin 31→E) (u : Fin 10→E) (d : E) (hs : u 7=0) (hr : u 8=0)
    (hH : ∀ x, evalR 41 (biChartAssignment y u x d) biProjectedRow2=0)
    (hJ : ∀ x, evalR 41 (biChartAssignment y u x d) biProjectedRow1=0)
    (hd : ConstantHeads (biChartAssignment y u 0 d))
    (hz : ∀ i : Fin 7, jetValues (biChartAssignment y u 1 d) 0 i=0) :
    JetThird (biChartAssignment y u 0 d) := by
  let z := biChartAssignment y u 1 d
  have hm (i : Fin 7) : jetHighValue z i=0 := by
    have he : jetValues z 0 i=0 := hz i
    rwa [jetValues,jet_lost_tangent z hs hr (hH 1),zero_add] at he
  refine ⟨hd,hH 0,hJ 0,?_,?_,?_⟩
  · exact (jet_zero_tail y u d _).symm.trans (hm 4)
  · exact (jet_zero_tail y u d _).symm.trans (hm 5)
  have h : jetTail z chartPacked044Value682+z 6*evalR 41 z biProjectedRow1-
      z 4*evalR 41 z biProjectedRow2*z 5=0 := hm 6
  rw [show evalR 41 z biProjectedRow1=0 from hJ 1,show evalR 41 z biProjectedRow2=0 from hH 1,
    mul_zero,mul_zero,zero_mul,sub_zero,add_zero] at h
  exact (jet_zero_tail y u d _).symm.trans h

theorem jet_third_unit (y : Fin 31→E) (u : Fin 10→E) (p d : E)
    (hp : p≠0) (hs : u 7=0) (hr : u 8=0)
    (hH : ∀ x, evalR 41 (biChartAssignment y u x d) biProjectedRow2=0)
    (hJ : ∀ x, evalR 41 (biChartAssignment y u x d) biProjectedRow1=0)
    (hd : ConstantHeads (biChartAssignment y u p d))
    (hz : ∀ i : Fin 7, finiteScalePick (finiteLowDegree i)
      ((finiteConstantPaired (NormalB.target (fun j => finiteJetMonomial j.val (y j)))
        (jetPoint (finiteLowRowJet u) p 1 d) (finiteBiScalar 0)).coeff (finiteLowDegree i))=0) :
    JetThird (biChartAssignment y u p d) := by
  have hm (i : Fin 7) : jetUpper y u p 1 d i=0 := by
    have he := jet_pair_read y u p 1 d 0 (by rw [hs,mul_zero]) (by rw [hr,mul_zero])
      (by rw [hH 1,mul_zero]) hz i
    have hl : jetLower y u p 1 d 0 i=jetLower y u 0 1 d 0 i := by
      simp only [jetLower,jetCut,jetInputs,jetMark,hs,hr,hH 1,mul_zero]
    rwa [hl,sub_self,zero_add] at he
  have h4 := hm 4
  have h5 := hm 5
  have h6 := hm 6
  change p*((1-1)*evalR 41 (biChartAssignment y u (p*1) 0) chartPacked044Value680+
    evalR 41 (biChartAssignment y u (p*1) d) chartPacked044Value680)=0 at h4
  change p*((1-1)*evalR 41 (biChartAssignment y u (p*1) 0) chartPacked044Value681+
    evalR 41 (biChartAssignment y u (p*1) d) chartPacked044Value681)=0 at h5
  change p*((1-1)*evalR 41 (biChartAssignment y u (p*1) 0) chartPacked044Value682+
    evalR 41 (biChartAssignment y u (p*1) d) chartPacked044Value682+
    d*evalR 41 (biChartAssignment y u 1 d) biProjectedRow1)-
    algebraMap ℚ E (1/2)*(p*1)*evalR 41 (biChartAssignment y u 1 d) biProjectedRow2*(2*u 5+p*d)=0 at h6
  rw [hJ 1,hH 1,mul_zero,add_zero,mul_zero,zero_mul,sub_zero] at h6
  simp only [sub_self,zero_mul,zero_add,mul_one] at h4 h5 h6
  exact ⟨hd,hH p,hJ p,(mul_eq_zero.mp h4).resolve_left hp,
    (mul_eq_zero.mp h5).resolve_left hp,(mul_eq_zero.mp h6).resolve_left hp⟩

#print axioms jet_lost_tangent
#print axioms jet_zero_tail
#print axioms jet_third_small
#print axioms jet_third_unit
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole
