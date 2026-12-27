import SevenAnchorWeights
import SevenJacobian
import VolumeCDF
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1500000

/-- Literal original 43 free coefficients of monic degree44 with the
43rd coefficient fixed to zero: original 37 maximizing coefficients,
row41/39 high pair, and the four genuinely free rows 0,1,2,4. -/
abbrev SevenOriginalIndex := (Fin 37 ⊕ Fin 2) ⊕ Fin 4

def sevenOriginalSlotIndex : SevenOriginalIndex→Fin 43
  | Sum.inl (Sum.inl i) => Fin.ofNat 43 (sevenSlots[i.val]!)
  | Sum.inl (Sum.inr i) => if i=0 then 41 else 39
  | Sum.inr i => Fin.ofNat 43 ([0,1,2,4][i.val]!)

theorem sevenOriginalSlotIndex_low_val : ∀ i:Fin 37,
    (sevenOriginalSlotIndex (.inl (.inl i))).val=sevenSlots[i.val]! := by decide +kernel
theorem sevenOriginalSlotIndex_high_val : ∀ i:Fin 2,
    (sevenOriginalSlotIndex (.inl (.inr i))).val=if i=0 then 41 else 39 := by decide +kernel
theorem sevenOriginalSlotIndex_free_val : ∀ i:Fin 4,
    (sevenOriginalSlotIndex (.inr i)).val=[0,1,2,4][i.val]! := by decide +kernel

theorem sevenOriginalSlotIndex_bijective : Function.Bijective sevenOriginalSlotIndex := by decide +kernel

def sevenOriginalSlotEquiv : SevenOriginalIndex≃Fin 43 :=
  Equiv.ofBijective sevenOriginalSlotIndex sevenOriginalSlotIndex_bijective

def sevenOriginalReorder : (Fin 43→ℝ) ≃ᵐ (SevenOriginalIndex→ℝ) :=
  MeasurableEquiv.piCongrLeft (fun _ : SevenOriginalIndex=>ℝ) sevenOriginalSlotEquiv.symm

theorem sevenOriginalReorder_preserving : MeasurePreserving sevenOriginalReorder
    (cubeLaw (Fin 43)) (cubeLaw SevenOriginalIndex) :=
  measurePreserving_piCongrLeft (fun _ : SevenOriginalIndex=>unitLaw) sevenOriginalSlotEquiv.symm

theorem sevenOriginalReorder_read (y:Fin 43→ℝ) (i:SevenOriginalIndex) :
    sevenOriginalReorder y i=y (sevenOriginalSlotIndex i) := by
  unfold sevenOriginalReorder
  have hh:=MeasurableEquiv.piCongrLeft_apply_apply (β:=fun _ : SevenOriginalIndex=>ℝ)
    sevenOriginalSlotEquiv.symm y (sevenOriginalSlotEquiv i)
  rw [sevenOriginalSlotEquiv.symm_apply_apply] at hh
  exact hh

/-- The actual original per-coefficient probability law splits exactly
into the low/anchor and high pair and independent four free coefficients.
This is an explicit original index permutation, not a new target model. -/
def sevenOriginalPhysicalSplit : (Fin 43→ℝ) ≃ᵐ (((Fin 37→ℝ)×(Fin 2→ℝ))×(Fin 4→ℝ)) :=
  (sevenOriginalReorder.trans
     (MeasurableEquiv.sumPiEquivProdPi (fun _ : SevenOriginalIndex=>ℝ))).trans
       (MeasurableEquiv.prodCongr (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 37⊕Fin 2=>ℝ))
         (MeasurableEquiv.refl (Fin 4→ℝ)))

theorem sevenOriginalPhysicalSplit_preserving : MeasurePreserving sevenOriginalPhysicalSplit
    (cubeLaw (Fin 43)) (((cubeLaw (Fin 37)).prod (cubeLaw (Fin 2))).prod (cubeLaw (Fin 4))) := by
  have h1 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : SevenOriginalIndex=>ℝ))
      (cubeLaw SevenOriginalIndex) ((cubeLaw (Fin 37⊕Fin 2)).prod (cubeLaw (Fin 4))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : SevenOriginalIndex=>unitLaw)
  have h2 : MeasurePreserving (MeasurableEquiv.sumPiEquivProdPi (fun _ : Fin 37⊕Fin 2=>ℝ))
      (cubeLaw (Fin 37⊕Fin 2)) ((cubeLaw (Fin 37)).prod (cubeLaw (Fin 2))) :=
    measurePreserving_sumPiEquivProdPi (fun _ : Fin 37⊕Fin 2=>unitLaw)
  exact (h2.prod (MeasurePreserving.id (cubeLaw (Fin 4)))).comp (h1.comp sevenOriginalReorder_preserving)

theorem sevenOriginalPhysicalSplit_low (y:Fin 43→ℝ) (i:Fin 37) :
    (sevenOriginalPhysicalSplit y).1.1 i=y (sevenOriginalSlotIndex (.inl (.inl i))) := by
  exact sevenOriginalReorder_read y (.inl (.inl i))
theorem sevenOriginalPhysicalSplit_high (y:Fin 43→ℝ) (i:Fin 2) :
    (sevenOriginalPhysicalSplit y).1.2 i=y (sevenOriginalSlotIndex (.inl (.inr i))) := by
  exact sevenOriginalReorder_read y (.inl (.inr i))
theorem sevenOriginalPhysicalSplit_free (y:Fin 43→ℝ) (i:Fin 4) :
    (sevenOriginalPhysicalSplit y).2 i=y (sevenOriginalSlotIndex (.inr i)) := by
  exact sevenOriginalReorder_read y (.inr i)

#print axioms sevenOriginalSlotIndex_low_val
#print axioms sevenOriginalSlotIndex_high_val
#print axioms sevenOriginalSlotIndex_free_val
#print axioms sevenOriginalSlotIndex_bijective
#print axioms sevenOriginalPhysicalSplit_preserving
#print axioms sevenOriginalPhysicalSplit_low
#print axioms sevenOriginalPhysicalSplit_high
#print axioms sevenOriginalPhysicalSplit_free
end
end ChapterSixVolume
