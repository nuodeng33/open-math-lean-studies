import JetWords.Regions.Link01
import SevenOriginalCoefficientSplit
import SevenPhysicalAnchorDirectionCube
import SevenPhysicalPrefixWindow
import SevenPhysicalScale
import SevenPhysicalFailureGeneric

-- SevenCertifiedPhysicalFailureDefinitions.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2100000
attribute [local irreducible] originalPrefixBad37

/-- Literal inverse high coordinates of the original residual chart. -/
def originalHighT (R:ℝ) (u:Fin 2→ℝ) : ℝ := Real.sqrt (|u 0|/R^3)
def originalHighK (R c:ℝ) (u:Fin 2→ℝ) : ℝ := |u 1-c*u 0|/(R^5*originalHighT R u)
def originalHighGamma (R:ℝ) (u:Fin 2→ℝ) : ℝ := u 0/R^3
def originalHighDelta (R c:ℝ) (u:Fin 2→ℝ) : ℝ := (u 1-c*u 0)/R^5

/-- A measurable original successful prefix cell for the actual physical
high point and actual normalized original low direction. -/
def originalPhysicalCellGood (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ) : Set (Fin 2→ℝ) :=
  {u | originalHighT R u∈Ioc (sevenTGrid n) (sevenTGrid (n+1)) ∧
       originalHighK R c u∈Ioc (sevenKGrid k) (sevenKGrid (k+1)) ∧
       z∉originalPrefixBad37 (n+1) k (originalHighGamma R u) (originalHighDelta R c u)}

/-- Failure means the original physical high point is residual and no
eligible original t/k cell certifies the physical prefix. This is an
actual named, measurable subset, not the unproved circuit image. -/
def originalPhysicalFailureSet (R c:ℝ) (z:Fin 37→ℝ) : Set (Fin 2→ℝ) :=
  sevenTKBad R c \ ⋃ n:Fin 24,⋃ k:Fin 288, originalPhysicalCellGood R c z n.val k.val

def originalPhysicalFailureFn (R c:ℝ) (z:Fin 37→ℝ) : (Fin 2→ℝ)→ℝ≥0∞ :=
  (originalPhysicalFailureSet R c z).indicator (fun _=>1)


end
end ChapterSixVolume
end

-- SevenOriginalPhysicalCoefficients.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 300000
attribute [local irreducible] physicalAnchorRadius physicalAnchorDirection physicalAnchorShift actualAnchorPartitionSet actualPhysicalPrefixRows

/-- All original physical coefficients, not a replacement normalization. -/
def sevenOriginalCoefficients (y : Fin 43→ℝ) (j:ℕ) : ℝ :=
  if h:j<43 then y ⟨j,h⟩ else if j=44 then 1 else 0

theorem sevenOriginalCoefficients_top (y:Fin 43→ℝ) :
    sevenOriginalCoefficients y 44=1 ∧ sevenOriginalCoefficients y 43=0 := by
  norm_num [sevenOriginalCoefficients]

private theorem originalSlot_succ_eq : ∀ i:Fin 36, sevenSlots[i.succ.val]! = sevenSlotAt i.val := by decide +kernel
private theorem originalSlot_zero_eq : sevenSlots[(0:Fin 37).val]! = 42 := by decide +kernel

theorem originalSplit_low_zero (y:Fin 43→ℝ) :
    (sevenOriginalPhysicalSplit y).1.1 0=sevenOriginalCoefficients y 42 := by
  rw [sevenOriginalPhysicalSplit_low]
  unfold sevenOriginalCoefficients
  rw [dite_eq_left (by decide : 42<43)]
  congr 1

theorem originalSplit_low_succ (y:Fin 43→ℝ) (i:Fin 36) :
    (sevenOriginalPhysicalSplit y).1.1 i.succ=sevenOriginalCoefficients y (sevenSlotAt i.val) := by
  have hlt : ∀ i:Fin 36, sevenSlotAt i.val<43 := by decide +kernel
  rw [sevenOriginalPhysicalSplit_low]
  unfold sevenOriginalCoefficients
  rw [dite_eq_left (hlt i)]
  congr 1
  apply Fin.ext
  rw [sevenOriginalSlotIndex_low_val,originalSlot_succ_eq]

theorem originalSplit_high_pair (y:Fin 43→ℝ) :
    (sevenOriginalPhysicalSplit y).1.2 0=sevenOriginalCoefficients y 41 ∧
    (sevenOriginalPhysicalSplit y).1.2 1=sevenOriginalCoefficients y 39 := by
  constructor
  · rw [sevenOriginalPhysicalSplit_high]
    unfold sevenOriginalCoefficients
    rw [dite_eq_left (by decide : 41<43)]
    congr 1
  · rw [sevenOriginalPhysicalSplit_high]
    unfold sevenOriginalCoefficients
    rw [dite_eq_left (by decide : 39<43)]
    congr 1

/-- The actual maximizing signed direction is the actual original coefficient
list divided by its own radius powers, including row42 and every tail row. -/
theorem originalPhysicalDirection_read (a:Fin 37) (b:Bool) (y:Fin 37→ℝ)
    (h:y∈actualAnchorPartitionSet (a,b)) (i:Fin 37) :
    physicalAnchorDirection a b y i=y i/(physicalAnchorRadius a y)^originalSevenWeight i := by
  unfold physicalAnchorDirection physicalAnchorRadius
  unfold actualAnchorPartitionSet at h
  exact originalSignedDirection_physical a (actualAnchorSign b) y h i

theorem originalPhysicalDirection_unit (a:Fin 37) (b:Bool) (y:Fin 37→ℝ)
    (h:y∈actualAnchorPartitionSet (a,b)) (i:Fin 37) :
    |physicalAnchorDirection a b y i|≤1 := by
  unfold physicalAnchorDirection
  unfold actualAnchorPartitionSet at h
  have hs : |actualAnchorSign b|=1 := by cases b <;> norm_num [actualAnchorSign]
  exact originalSignedDirection_unitCube a (actualAnchorSign b) hs y h i

#print axioms originalSplit_low_zero
#print axioms originalSplit_low_succ
#print axioms originalSplit_high_pair
#print axioms originalPhysicalDirection_read
#print axioms originalPhysicalDirection_unit
end
end ChapterSixVolume
end

-- SevenCentralActualTarget.lean
section
open Polynomial
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

def sevenCentralBlock (lo hi:ℕ) (v:ℕ → ℝ):Polynomial ℝ:=
  ∑ j∈Finset.Icc lo hi,monomial j (v j)

theorem sevenCentralBlock_degree (lo hi:ℕ) (v:ℕ → ℝ):
    (sevenCentralBlock lo hi v).natDegree ≤ hi:=by
  unfold sevenCentralBlock
  apply natDegree_sum_le_of_forall_le
  intro j hj
  exact (natDegree_monomial_le _).trans (Finset.mem_Icc.mp hj).2

theorem sevenCentralBlock_coeff (lo hi i:ℕ) (v:ℕ → ℝ):
    (sevenCentralBlock lo hi v).coeff i=
      if i∈Finset.Icc lo hi then v i else 0:=by
  unfold sevenCentralBlock
  rw [finsetSum_coeff]
  by_cases h:i∈Finset.Icc lo hi
  · rw [ite_eq_left h,Finset.sum_eq_single i]
    · simp
    · intro j _ hne
      simp [coeff_monomial,Ne.symm hne]
    · intro hn
      exact (hn h).elim
  · rw [ite_eq_right h]
    apply Finset.sum_eq_zero
    intro j hj
    have hne:j≠i:=by intro he;subst j;exact h hj
    simp [coeff_monomial,Ne.symm hne]

def sevenCentralSlotValue (s:ℝ) (b:Fin 45 → ℝ) (k:ℕ):ℝ:=
  if hk:k<45 then sevenNormSlots (s^2) (s^3) b ⟨k,hk⟩ else 0

def sevenCentralEvenTarget (s:ℝ) (b:Fin 45 → ℝ):Polynomial ℝ:=
  sevenCentralBlock 3 20 (fun j=>sevenCentralSlotValue s b (2*j))

def sevenCentralOddTarget (s:ℝ) (b:Fin 45 → ℝ):Polynomial ℝ:=
  sevenCentralBlock 1 19 (fun j=>sevenCentralSlotValue s b (2*j+1))

def sevenCentralOmegaTarget (r c Ω:ℝ) (b:Fin 45 → ℝ) (s:ℝ):Fin 38 → ℝ:=
  sevenCentralOmegaVec r (-c*s^2) (Ω*s^5)
    (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b)

theorem sevenCentralOddTarget_xi (s Ω:ℝ) (b:Fin 45 → ℝ)
    (h:b 39=Ω):
    (sevenCentralOddTarget s b).coeff 19=Ω*s^5:=by
  unfold sevenCentralOddTarget
  rw [sevenCentralBlock_coeff,ite_eq_left (by decide)]
  change sevenCentralSlotValue s b 39=Ω*s^5
  norm_num [sevenCentralSlotValue,sevenNormSlots,h]
  ring

theorem sevenCentralGraphActiveIndex_lt (j:Fin 36):sevenGraphActiveIndex j<45:=by
  rcases sevenGraphActiveIndex_cases j with h|h <;> omega

theorem sevenCentralTargetRow_exact (s:ℝ) (b:Fin 45 → ℝ) (j:Fin 36):
    sevenCentralThetaRow (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b)
      (sevenGraphActiveIndex j)=
      sevenNormSlots (s^2) (s^3) b
        ⟨sevenGraphActiveIndex j,sevenCentralGraphActiveIndex_lt j⟩:=by
  rcases sevenGraphActiveIndex_cases j with h|h
  · have hk:2*(sevenGraphActiveIndex j/2)=sevenGraphActiveIndex j:=by omega
    have hm:sevenGraphActiveIndex j/2∈Finset.Icc (3:ℕ) 20:=Finset.mem_Icc.mpr h.2
    simp only [sevenCentralThetaRow,ite_eq_left h.1,sevenCentralEvenTarget,sevenCentralBlock_coeff,ite_eq_left hm,hk,
      sevenCentralSlotValue,dite_eq_left (sevenCentralGraphActiveIndex_lt j)]
  · have hk:2*(sevenGraphActiveIndex j/2)+1=sevenGraphActiveIndex j:=by omega
    have hm:sevenGraphActiveIndex j/2∈Finset.Icc (1:ℕ) 19:=Finset.mem_Icc.mpr ⟨h.2.1,h.2.2.trans (by decide)⟩
    have hne:¬sevenGraphActiveIndex j%2=0:=by omega
    simp only [sevenCentralThetaRow,ite_eq_right hne,sevenCentralOddTarget,sevenCentralBlock_coeff,ite_eq_left hm,hk,
      sevenCentralSlotValue,dite_eq_left (sevenCentralGraphActiveIndex_lt j)]

theorem sevenCentralOmegaTarget_inverse (r c Ω s:ℝ) (b:Fin 45 → ℝ) (hb:b 39=Ω):
    (sevenCentralF r).mulVec (sevenCentralOmegaTarget r c Ω b s)=
      sevenCentralThetaVec (-c*s^2) (Ω*s^5) (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b):=
  sevenCentralF_inverse r (-c*s^2) (Ω*s^5) (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b)
    (sevenCentralBlock_degree _ _ _) (sevenCentralBlock_degree _ _ _)
    (sevenCentralOddTarget_xi s Ω b hb)

theorem sevenCentralSlotValue_continuous (b:Fin 45 → ℝ) (k:ℕ):
    Continuous (fun s=>sevenCentralSlotValue s b k):=by
  by_cases h:k<45
  · by_cases hp:k%2=0
    · simp only [sevenCentralSlotValue,dite_eq_left h,sevenNormSlots,ite_eq_left hp]
      exact continuous_const.mul ((continuous_id.pow 2).pow _)
    · simp only [sevenCentralSlotValue,dite_eq_left h,sevenNormSlots,ite_eq_right hp]
      exact ((continuous_id.pow 3).mul continuous_const).mul ((continuous_id.pow 2).pow _)
  · simp only [sevenCentralSlotValue,dite_eq_right h]
    exact continuous_const

theorem sevenCentralBlockTaylor_continuous (lo hi i:ℕ) (v:ℝ → ℕ → ℝ) (r:ℝ)
    (hv:∀ k,Continuous (fun s=>v s k)):
    Continuous (fun s=>(taylor r (sevenCentralBlock lo hi (v s))).coeff i):=by
  have he:(fun s=>(taylor r (sevenCentralBlock lo hi (v s))).coeff i)=
      fun s=>∑ j∈Finset.range (hi+1),
        (if j∈Finset.Icc lo hi then v s j else 0)*(Nat.choose j i:ℝ)*r^(j-i):=by
    funext s
    rw [sevenTaylorCoeffRange _ _ _ _ (sevenCentralBlock_degree lo hi (v s))]
    simp only [sevenCentralBlock_coeff]
  rw [he]
  apply continuous_finsetSum
  intro j _
  by_cases h:j∈Finset.Icc lo hi
  · simp only [ite_eq_left h]
    exact ((hv j).mul continuous_const).mul continuous_const
  · simp only [ite_eq_right h,zero_mul]
    exact continuous_const

theorem sevenCentralOmegaTarget_continuous (r c Ω:ℝ) (b:Fin 45 → ℝ):
    Continuous (sevenCentralOmegaTarget r c Ω b):=by
  apply continuous_pi
  intro k
  refine @Fin.addCases 2 36 (fun k=>Continuous (fun s=>sevenCentralOmegaTarget r c Ω b s k)) ?_ ?_ k
  · intro j
    by_cases h:j=0
    · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_left,ite_eq_left h]
      exact continuous_const.mul (continuous_id.pow 2)
    · simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_left,ite_eq_right h]
      exact continuous_const.mul (continuous_id.pow 5)
  · intro j
    let k:=sevenGraphActiveIndex j
    simp only [sevenCentralOmegaTarget,sevenCentralOmegaVec,Fin.addCases_right]
    change Continuous (fun s=>sevenCentralOmegaRow r (-c*s^2)
      (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b) k)
    by_cases hp:k%2=0
    · simp only [sevenCentralOmegaRow,ite_eq_left hp]
      apply Continuous.add
      · exact sevenCentralBlockTaylor_continuous 3 20 (k/2)
          (fun s j=>sevenCentralSlotValue s b (2*j)) (-r) (fun _=>sevenCentralSlotValue_continuous b _)
      · change Continuous (fun s:ℝ=>if k=40 then 462*r*(-c*s^2) else 0)
        by_cases hk:k=40
        · have he:(fun s:ℝ=>if k=40 then 462*r*(-c*s^2) else 0)=
              (fun s:ℝ=>462*r*(-c*s^2)):=by
            funext s
            exact ite_eq_left hk
          rw [he]
          exact continuous_const.mul (continuous_const.mul (continuous_id.pow 2))
        · have he:(fun s:ℝ=>if k=40 then 462*r*(-c*s^2) else 0)=
              (fun _ :ℝ=>0):=by
            funext s
            exact ite_eq_right hk
          rw [he]
          exact continuous_const
    · simp only [sevenCentralOmegaRow,ite_eq_right hp]
      exact sevenCentralBlockTaylor_continuous 1 19 (k/2)
        (fun s j=>sevenCentralSlotValue s b (2*j+1)) (-r) (fun _=>sevenCentralSlotValue_continuous b _)

#print axioms sevenCentralOmegaTarget_inverse
#print axioms sevenCentralOmegaTarget_continuous
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointBase.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 400000
attribute [local irreducible] originalPrefixBad37 originalPhysicalFailureSet originalPhysicalCellGood sevenTKBad originalHighT originalHighK originalHighGamma originalHighDelta physicalAnchorRadius physicalAnchorShift physicalAnchorDirection actualAnchorPartitionSet sevenTGrid sevenKGrid

/-- Literal physical original two-block sample coordinates. -/
abbrev SevenPhysicalSample := (Fin 37→ℝ)×(Fin 2→ℝ)

def physicalSampleRadius (a:Fin 37) (p:SevenPhysicalSample):ℝ:=physicalAnchorRadius a p.1
def physicalSampleShift (a:Fin 37) (b:Bool) (p:SevenPhysicalSample):ℝ:=physicalAnchorShift a b p.1
def physicalSampleDirection (a:Fin 37) (b:Bool) (p:SevenPhysicalSample):Fin 37→ℝ:=physicalAnchorDirection a b p.1

theorem physicalAnchorShift_measurable (a:Fin 37) (b:Bool) : Measurable (physicalAnchorShift a b) := by
  unfold physicalAnchorShift
  exact (measurable_const.mul ((physicalAnchorRadius_measurable a).pow_const _)).mul
      (((measurable_pi_apply 0).comp (physicalAnchorDirection_measurable a b)).div_const _)

theorem physicalSampleRadius_measurable (a:Fin 37) : Measurable (physicalSampleRadius a) :=
  (physicalAnchorRadius_measurable a).comp measurable_fst
theorem physicalSampleShift_measurable (a:Fin 37) (b:Bool) : Measurable (physicalSampleShift a b) :=
  (physicalAnchorShift_measurable a b).comp measurable_fst
theorem physicalSampleDirection_measurable (a:Fin 37) (b:Bool) : Measurable (physicalSampleDirection a b) :=
  (physicalAnchorDirection_measurable a b).comp measurable_fst
theorem sampleHigh0_measurable : Measurable (fun p:SevenPhysicalSample=>p.2 0) :=
  (measurable_pi_apply 0).comp measurable_snd
theorem sampleHigh1_measurable : Measurable (fun p:SevenPhysicalSample=>p.2 1) :=
  (measurable_pi_apply 1).comp measurable_snd


#print axioms physicalAnchorShift_measurable
#print axioms physicalSampleDirection_measurable

end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureCompare.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 120000
attribute [local irreducible] originalPhysicalFailureFn originalPhysicalFailureSet sevenTKBad originalPhysicalCellGood

theorem originalPhysicalFailureFn_le_indicator (R c:ℝ) (z:Fin 37→ℝ)
    (u:Fin 2→ℝ) (i:Fin 24) (j:Fin 288) (F:Set (Fin 37→ℝ))
    (h : z∉F → u∈originalPhysicalCellGood R c z i.val j.val) :
    originalPhysicalFailureFn R c z u ≤ F.indicator (fun _ => (1:ℝ≥0∞)) z := by
  unfold originalPhysicalFailureFn originalPhysicalFailureSet
  exact physical_failure_indicator_generic (sevenTKBad R c)
    (fun (i:Fin 24) (j:Fin 288)=>originalPhysicalCellGood R c z i.val j.val) F u z i j h

#print axioms originalPhysicalFailureFn_le_indicator
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalHighMeasurable.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 180000
attribute [local irreducible] originalHighT originalHighK originalHighGamma originalHighDelta
theorem originalHighT_measurable (R:ℝ) : Measurable (originalHighT R) := by
  unfold originalHighT
  have h0 : Measurable (fun u : Fin 2→ℝ => u 0) := measurable_pi_apply 0
  exact Real.continuous_sqrt.measurable.comp ((continuous_abs.measurable.comp h0).div_const (R^3))
theorem originalHighK_measurable (R c:ℝ) : Measurable (originalHighK R c) := by
  unfold originalHighK
  have h0 : Measurable (fun u : Fin 2→ℝ => u 0) := measurable_pi_apply 0
  have h1 : Measurable (fun u : Fin 2→ℝ => u 1) := measurable_pi_apply 1
  have hs : Measurable (fun u : Fin 2→ℝ => u 1-c*u 0) := h1.sub (h0.const_mul c)
  exact (continuous_abs.measurable.comp hs).div ((originalHighT_measurable R).const_mul (R^5))
theorem originalHighGamma_measurable (R:ℝ) : Measurable (originalHighGamma R) := by
  unfold originalHighGamma
  exact (measurable_pi_apply (0:Fin 2)).div_const _
theorem originalHighDelta_measurable (R c:ℝ) : Measurable (originalHighDelta R c) := by
  unfold originalHighDelta
  have h0 : Measurable (fun u : Fin 2→ℝ => u 0) := measurable_pi_apply 0
  have h1 : Measurable (fun u : Fin 2→ℝ => u 1) := measurable_pi_apply 1
  exact (h1.sub (h0.const_mul c)).div_const _
#print axioms originalHighT_measurable
#print axioms originalHighK_measurable
#print axioms originalHighGamma_measurable
#print axioms originalHighDelta_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalCellMembership.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 100000
attribute [local irreducible] originalPrefixBad37 originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta sevenTGrid sevenKGrid

theorem originalPhysicalCellGood_of_inverse (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ)
    (u:Fin 2→ℝ) (t κ γ δ:ℝ)
    (ht:t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)))
    (hk:κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)))
    (hT:originalHighT R u=t) (hK:originalHighK R c u=κ)
    (hG:originalHighGamma R u=γ) (hD:originalHighDelta R c u=δ)
    (hf:z∉originalPrefixBad37 (n+1) k γ δ) :
    u∈originalPhysicalCellGood R c z n k := by
  unfold originalPhysicalCellGood
  change originalHighT R u∈Ioc (sevenTGrid n) (sevenTGrid (n+1)) ∧
      originalHighK R c u∈Ioc (sevenKGrid k) (sevenKGrid (k+1)) ∧
      z∉originalPrefixBad37 (n+1) k (originalHighGamma R u) (originalHighDelta R c u)
  rw [hT,hK,hG,hD]
  exact ⟨ht,hk,hf⟩
#print axioms originalPhysicalCellGood_of_inverse
end
end ChapterSixVolume
end
