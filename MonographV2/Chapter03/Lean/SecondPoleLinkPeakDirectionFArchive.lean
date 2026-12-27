import SecondPoleLinkPeakDirectionRowAgreement
import BReflection.TransferCerts.Batch14
import BReflection.TransferCerts.Batch02
import BReflection.TransferCerts.Batch12
import BReflection.TransferCerts.Batch11
import SecondPoleLinkPeakDirectionFHeads
import SecondPoleLinkPeakDirectionRequirements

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

def agrees {n : ℕ} (slot : Fin 11→Fin (n+2)) (fuel : ℕ)
    (is : List (Fin 11)) (ps : List ℕ) :=
  is.all (fun i=>Balanced.digitCheck slot (landed i)) &&
    decide ((is.map fun i=>Balanced.packedRow slot (landed i))=
      ps.map (fun u=>Ninth.scaledArchive (unpackSPoly fuel u)))

variable {K : Type} [Field K] [CharP K 31] {x : Fin 13→K}

theorem affine_excluded {n : ℕ} {slot : Fin 11→Fin (n+2)} {fuel : ℕ}
    {is : List (Fin 11)} {ps : List ℕ}
    (ok : agrees slot fuel is ps=true) (bad : Pending.excludes n fuel ps)
    (h : ∀ i,evalTerms (landed i) (pack x)=0) (y : ℕ→K)
    (e : Ninth.chartVal (n:=n) y ∘ slot=pack x) : False := by
  let _ : Algebra (ZMod 31) K := (ZMod.castHom (dvd_refl 31) K).toAlgebra
  simp only [agrees,Bool.and_eq_true,decide_eq_true_eq] at ok
  apply bad y
  intro u hu
  have a := List.mem_map_of_mem (f:=fun v=>Ninth.scaledArchive (unpackSPoly fuel v)) hu
  rw [←ok.2] at a
  obtain ⟨i,hi,eq⟩ := List.mem_map.mp a
  apply Balanced.packed_archive_zero slot (landed i) _ _ (List.all_eq_true.mp ok.1 i hi) eq
  rw [e,h]

theorem affine_constant {n : ℕ} {slot : Fin 11→Fin (n+2)} (i : Fin 11) (k : ℕ)
    (digit : Balanced.digitCheck slot (landed i)=true)
    (ok : Balanced.packedRow slot (landed i)=[(0,k)]) (nk : ¬31∣k)
    (h : ∀ j,evalTerms (landed j) (pack x)=0) (y : ℕ→K)
    (e : Ninth.chartVal (n:=n) y ∘ slot=pack x) : False := by
  have b := Balanced.packedRow_eval slot (landed i) y (Balanced.digitCheck_sound _ _ digit)
  rw [ok,e,h i] at b
  simp only [evalSPoly,evalMKey_zero,mul_one,add_zero] at b
  exact nk ((CharP.cast_eq_zero_iff K 31 k).mp b)

#print axioms agrees
#print axioms affine_excluded
#print axioms affine_constant

set_option maxHeartbeats 75000000 in
theorem reject_a (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 0)=1) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 2
    | 1 => x 3
    | 2 => x 5
    | 3 => x 6
    | 4 => x 8
    | 5 => x 7
    | 6 => x 10
    | 7 => x 11
    | 8 => x 12
    | _ => 0
  refine affine_excluded (n:=9) (slot:=![1,2,3,4,5,6,7,8,9,10,0]) (fuel:=69)
    (is:=[0,1,2,3,4,5,6,7,8,9,10]) (ps:=TransferCerts.sys198_reflection_tenth_complete_f0a_orig)
    (compare_individually (n:=9) (p:=[0,1,2,3,4,5,6,7,8,9,10]) (slot:=![1,2,3,4,5,6,7,8,9,10,0]) (f:=69) (z:=TransferCerts.sys198_reflection_tenth_complete_f0a_orig) landed (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys198_reflection_tenth_complete_f0a_unit_ideal) h y ?_
  funext i
  fin_cases i
  · exact one.symm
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

#print axioms reject_a
set_option maxHeartbeats 75000000 in
theorem reject_d (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 1)=1) (prior : ∀ i : Fin 9,i<1 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 3
    | 1 => x 5
    | 2 => x 6
    | 3 => x 8
    | 4 => x 7
    | 5 => x 10
    | 6 => x 11
    | 7 => x 12
    | _ => 0
  refine affine_excluded (n:=8) (slot:=![0,1,2,3,4,5,6,7,8,9,0]) (fuel:=12)
    (is:=[0,1,2,3,4,5,6,7,8,9,10]) (ps:=TransferCerts.sys199_reflection_tenth_complete_f0d_orig)
    (compare_individually (n:=8) (p:=[0,1,2,3,4,5,6,7,8,9,10]) (slot:=![0,1,2,3,4,5,6,7,8,9,0]) (f:=12) (z:=TransferCerts.sys199_reflection_tenth_complete_f0d_orig) landed (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys199_reflection_tenth_complete_f0d_unit_ideal) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms reject_d
set_option maxHeartbeats 75000000 in
theorem reject_x (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 2)=1) (prior : ∀ i : Fin 9,i<2 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 5
    | 1 => x 6
    | 2 => x 8
    | 3 => x 7
    | 4 => x 10
    | 5 => x 11
    | 6 => x 12
    | _ => 0
  refine affine_excluded (n:=7) (slot:=![0,0,1,2,3,4,5,6,7,8,0]) (fuel:=7)
    (is:=[0,1,2,3,4,5,6,7,8,9,10]) (ps:=TransferCerts.sys202_reflection_tenth_complete_f0x_orig)
    (compare_individually (n:=7) (p:=[0,1,2,3,4,5,6,7,8,9,10]) (slot:=![0,0,1,2,3,4,5,6,7,8,0]) (f:=7) (z:=TransferCerts.sys202_reflection_tenth_complete_f0x_orig) landed (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys202_reflection_tenth_complete_f0x_unit_ideal) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms reject_x
set_option maxHeartbeats 75000000 in
theorem reject_t (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 3)=1) (prior : ∀ i : Fin 9,i<3 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 6
    | 1 => x 8
    | 2 => x 7
    | 3 => x 10
    | 4 => x 11
    | 5 => x 12
    | _ => 0
  refine affine_excluded (n:=6) (slot:=![0,0,0,1,2,3,4,5,6,7,0]) (fuel:=7)
    (is:=[0,1,2,3,4,5,6,7,8,9,10]) (ps:=TransferCerts.sys201_reflection_tenth_complete_f0t_orig)
    (compare_individually (n:=6) (p:=[0,1,2,3,4,5,6,7,8,9,10]) (slot:=![0,0,0,1,2,3,4,5,6,7,0]) (f:=7) (z:=TransferCerts.sys201_reflection_tenth_complete_f0t_orig) landed (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys201_reflection_tenth_complete_f0t_unit_ideal) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms reject_t
set_option maxHeartbeats 75000000 in
theorem reject_u (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 4)=1) (prior : ∀ i : Fin 9,i<4 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 8
    | 1 => x 7
    | 2 => x 10
    | 3 => x 11
    | 4 => x 12
    | _ => 0
  refine affine_constant (n:=5) (slot:=![0,0,0,0,1,2,3,4,5,6,0]) 1 19
    (by decide +kernel) (by decide +kernel) (by decide) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact (prior 3 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms reject_u
set_option maxHeartbeats 75000000 in
theorem reject_s (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 5)=1) (prior : ∀ i : Fin 9,i<5 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 8
    | 1 => x 10
    | 2 => x 11
    | 3 => x 12
    | _ => 0
  refine affine_constant (n:=4) (slot:=![0,0,0,0,0,2,1,3,4,5,0]) 8 12
    (by decide +kernel) (by decide +kernel) (by decide) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact (prior 3 (by decide)).symm
  · exact (prior 4 (by decide)).symm
  · rfl
  · exact one.symm
  · rfl
  · rfl
  · rfl
  · rfl

#print axioms reject_s
set_option maxHeartbeats 75000000 in
theorem reject_b (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 6)=1) (prior : ∀ i : Fin 9,i<6 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 8
    | 1 => x 11
    | 2 => x 12
    | _ => 0
  refine affine_constant (n:=3) (slot:=![0,0,0,0,0,2,0,1,3,4,0]) 2 11
    (by decide +kernel) (by decide +kernel) (by decide) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact (prior 3 (by decide)).symm
  · exact (prior 4 (by decide)).symm
  · rfl
  · exact (prior 5 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl
  · rfl

#print axioms reject_b
set_option maxHeartbeats 75000000 in
theorem reject_g (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 7)=1) (prior : ∀ i : Fin 9,i<7 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 8
    | 1 => x 12
    | _ => 0
  refine affine_constant (n:=2) (slot:=![0,0,0,0,0,2,0,0,1,3,0]) 0 23
    (by decide +kernel) (by decide +kernel) (by decide) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact (prior 3 (by decide)).symm
  · exact (prior 4 (by decide)).symm
  · rfl
  · exact (prior 5 (by decide)).symm
  · exact (prior 6 (by decide)).symm
  · exact one.symm
  · rfl
  · rfl

#print axioms reject_g
set_option maxHeartbeats 75000000 in
theorem reject_r (h : ∀ i,evalTerms (landed i) (pack x)=0)
    (one : x (idx 8)=1) (prior : ∀ i : Fin 9,i<8 → x (idx i)=0) : False := by
  let y : ℕ→K := fun i=>match i with
    | 0 => x 8
    | _ => 0
  refine affine_excluded (n:=1) (slot:=![0,0,0,0,0,2,0,0,0,1,0]) (fuel:=4)
    (is:=[6,10]) (ps:=TransferCerts.sys200_reflection_tenth_complete_f0r_orig)
    (compare_individually (n:=1) (p:=[6,10]) (slot:=![0,0,0,0,0,2,0,0,0,1,0]) (f:=4) (z:=TransferCerts.sys200_reflection_tenth_complete_f0r_orig) landed (by decide +kernel) (by intro j;fin_cases j <;> decide +kernel)) (Pending.from_unit TransferCerts.sys200_reflection_tenth_complete_f0r_unit_ideal) h y ?_
  funext i
  fin_cases i
  · exact (prior 0 (by decide)).symm
  · exact (prior 1 (by decide)).symm
  · exact (prior 2 (by decide)).symm
  · exact (prior 3 (by decide)).symm
  · exact (prior 4 (by decide)).symm
  · rfl
  · exact (prior 5 (by decide)).symm
  · exact (prior 6 (by decide)).symm
  · exact (prior 7 (by decide)).symm
  · exact one.symm
  · rfl

#print axioms reject_r

omit [CharP K 31] in
theorem reject_finite {Γ : Type} [LinearOrderedCommGroupWithZero Γ] [IsAlgClosed K]
    {V : Valuation K Γ} [CharP (ResidueField V.valuationSubring) 31]
    (e : FiniteInput x) (t : Bound V x) : False := by
  obtain ⟨p,k,one,prior⟩ := t.scale
  have h := e.gives p
  fin_cases k
  · exact reject_a h one
  · exact reject_d h one prior
  · exact reject_x h one prior
  · exact reject_t h one prior
  · exact reject_u h one prior
  · exact reject_s h one prior
  · exact reject_b h one prior
  · exact reject_g h one prior
  · exact reject_r h one prior

#print axioms reject_finite
end FCorner
end
end MultiplicationBudget.BReflection.Semilinear.SecondPole.Directional.Chart31
