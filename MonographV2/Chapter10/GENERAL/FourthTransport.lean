import AmbientExtract
import GateSlotSplit
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def fourthBase (m:ℕ) (hm:4≤m) (p:SplitRest (fourthSlots m hm)) : CenteredData :=
  packedData m (insertSlots (fourthSlots m hm) (p,fun _=>0)).1

lemma fourthBase_smooth (m:ℕ) (hm:4≤m) : CenteredSmooth (fourthBase m hm) := by
  let g : SplitRest (fourthSlots m hm)→(FreeIndex m→ℝ) :=
    fun p=>(insertSlots (fourthSlots m hm) (p,fun _=>0)).1
  have hg : ContDiff ℝ 1 g := contDiff_fst.comp
    ((insertSlots_smooth _).comp (contDiff_id.prodMk contDiff_const))
  have h := packedData_smooth m
  exact ⟨h.ha.comp hg,h.hb.comp hg,h.hlam.comp hg,fun _=>(h.hc _).comp hg,
    fun _ _=>(h.hu _ _).comp hg,fun _ _=>(h.hd _ _).comp hg,
    fun _=>(h.hr _).comp hg,fun _ _=>(h.hp _ _).comp hg⟩

def fourthShift (m:ℕ) (hm:4≤m) (p:SplitRest (fourthSlots m hm) × R4) : R4 :=
  ![p.2 0,p.2 1,p.2 2+(fourthBase m hm p.1).d 4 2*(fourthBase m hm p.1).u 3 1,
    p.2 3+(fourthBase m hm p.1).d 4 2*(fourthBase m hm p.1).u 3 0]

def fourthQ (m:ℕ) (hm:4≤m) (p:SplitRest (fourthSlots m hm) × R4) : ChartAmbient m :=
  centeredAmbientCompile m (insertSlots (fourthSlots m hm) (p.1,fourthShift m hm p))

theorem fourthQ_smooth (m:ℕ) (hm:4≤m) : ContDiff ℝ 1 (fourthQ m hm) := by
  apply (centeredAmbientCompile_smooth m).comp
  apply (insertSlots_smooth _).comp
  apply ContDiff.prodMk contDiff_fst
  apply contDiff_pi.mpr
  intro i
  have h := fourthBase_smooth m hm
  fin_cases i
  · change ContDiff ℝ 1 (fun p : SplitRest (fourthSlots m hm) × R4 => p.2 0)
    exact (contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 0).comp contDiff_snd
  · change ContDiff ℝ 1 (fun p : SplitRest (fourthSlots m hm) × R4 => p.2 1)
    exact (contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 1).comp contDiff_snd
  · exact ((contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 2).comp contDiff_snd).add
      (((h.hd 4 2).comp contDiff_fst).mul ((h.hu 3 1).comp contDiff_fst))
  · exact ((contDiff_apply ℝ (fun _ : Fin 4=>ℝ) 3).comp contDiff_snd).add
      (((h.hd 4 2).comp contDiff_fst).mul ((h.hu 3 0).comp contDiff_fst))

lemma fourthBase_slot_rest (m:ℕ) (hm:4≤m) (y:ChartAmbient m) {r i:ℕ}
    (hr:r<2*m+1) (hi:i<m+2) (hf:¬(r<2*m∧i=r/2+1))
    (hrest:freeSlot m r i hr hi hf∉Set.range (fourthSlots m hm)) :
    slots m (fillFree m (insertSlots (fourthSlots m hm) ((splitSlots (fourthSlots m hm) y).1,fun _=>0)).1) r i =
      slots m (fillFree m y.1) r i := by
  rw [fillFree_slot hr hi hf,fillFree_slot hr hi hf]
  exact insertSlots_rest _ _ ⟨_,hrest⟩

lemma fourthOff (m:ℕ) (hm:4≤m) {r i:ℕ}
    (hr:r<2*m+1) (hi:i<m+2) (hf:¬(r<2*m∧i=r/2+1))
    (hOff:r≠5 ∧ (r≠7∨i≠1∧i≠2)) :
    freeSlot m r i hr hi hf∉Set.range (fourthSlots m hm) := by
  rintro ⟨k,h⟩
  have hrow := congrArg (fun a:FreeIndex m=>a.val.val/(m+2)) h
  have hcol := congrArg (fun a:FreeIndex m=>a.val.val%(m+2)) h
  unfold fourthSlots at hrow hcol
  rw [freeSlot_row,freeSlot_row] at hrow
  rw [freeSlot_col,freeSlot_col] at hcol
  fin_cases k <;> norm_num at * <;> omega

lemma fourthBase_coeff (m:ℕ) (hm:4≤m) (y:ChartAmbient m) :
    (fourthBase m hm (splitSlots (fourthSlots m hm) y).1).d 4 2=(packedData m y.1).d 4 2 ∧
    (fourthBase m hm (splitSlots (fourthSlots m hm) y).1).u 3 1=(packedData m y.1).u 3 1 ∧
    (fourthBase m hm (splitSlots (fourthSlots m hm) y).1).u 3 0=(packedData m y.1).u 3 0 := by
  unfold fourthBase packedData
  refine ⟨?_,?_,?_⟩
  · apply fourthBase_slot_rest m hm y (r:=7) (i:=3) (by omega) (by omega) (by omega)
    exact fourthOff m hm _ _ _ (by omega)
  · apply fourthBase_slot_rest m hm y (r:=4) (i:=2) (by omega) (by omega) (by omega)
    exact fourthOff m hm _ _ _ (by omega)
  · apply fourthBase_slot_rest m hm y (r:=4) (i:=1) (by omega) (by omega) (by omega)
    exact fourthOff m hm _ _ _ (by omega)

lemma fourth_selected (m:ℕ) (hm:4≤m) (y:ChartAmbient m) :
    (splitSlots (fourthSlots m hm) y).2 0=(packedData m y.1).d 3 1 ∧
    (splitSlots (fourthSlots m hm) y).2 1=(packedData m y.1).d 3 0 ∧
    (splitSlots (fourthSlots m hm) y).2 2=(packedData m y.1).d 4 1 ∧
    (splitSlots (fourthSlots m hm) y).2 3=(packedData m y.1).d 4 0 := by
  refine ⟨?_,?_,?_,?_⟩
  all_goals
    simp only [splitSlots,fourthSlots,packedData]
    symm
    apply fillFree_slot

def fourthFeature (p:CenteredData) : R4 :=
  ![p.d 3 1,p.d 3 0,p.d 4 1-p.d 4 2*p.u 3 1,p.d 4 0-p.d 4 2*p.u 3 0]

def fourthRawBad (m:ℕ) (_hm:4≤m) : Set (ChartAmbient m) :=
  {x | x∈chartDomain m ∧ ((fourthFeature (ambientExtractData m x.1)) 0*
    (fourthFeature (ambientExtractData m x.1)) 1=0 ∧
    (fourthFeature (ambientExtractData m x.1)) 2*(fourthFeature (ambientExtractData m x.1)) 3=0)}

theorem fourthRawBad_cover (m:ℕ) (hm:4≤m) :
    fourthRawBad m hm ⊆ fourthQ m hm '' (fourthBad : Set (SplitRest (fourthSlots m hm) × R4)) := by
  intro x hx
  let y := centeredAmbientExtract m x
  let p := ambientExtractData m x.1
  let q := packedData m y.1
  have hag : CenteredAgree m q p := packedData_pack_agree (by omega) p
  dsimp only [q] at hag
  let v := fourthFeature p
  have hb := fourthBase_coeff m hm y
  have hs := fourth_selected m hm y
  have hv : fourthShift m hm ((splitSlots (fourthSlots m hm) y).1,v)=(splitSlots (fourthSlots m hm) y).2 := by
    funext i
    fin_cases i
    · change p.d 3 1=(splitSlots (fourthSlots m hm) y).2 0
      rw [hs.1,hag.hd 3 (by omega) (by omega) 1 (by omega)]
    · change p.d 3 0=(splitSlots (fourthSlots m hm) y).2 1
      rw [hs.2.1,hag.hd 3 (by omega) (by omega) 0 (by omega)]
    · change p.d 4 1-p.d 4 2*p.u 3 1+(fourthBase m hm (splitSlots (fourthSlots m hm) y).1).d 4 2*(fourthBase m hm (splitSlots (fourthSlots m hm) y).1).u 3 1=(splitSlots (fourthSlots m hm) y).2 2
      rw [hs.2.2.1,hb.1,hb.2.1,hag.hd 4 (by omega) (by omega) 1 (by omega),
        hag.hd 4 (by omega) (by omega) 2 (by omega),hag.hu 3 (by omega) (by omega) 1 (by omega)]
      ring
    · change p.d 4 0-p.d 4 2*p.u 3 0+(fourthBase m hm (splitSlots (fourthSlots m hm) y).1).d 4 2*(fourthBase m hm (splitSlots (fourthSlots m hm) y).1).u 3 0=(splitSlots (fourthSlots m hm) y).2 3
      rw [hs.2.2.2,hb.1,hb.2.2,hag.hd 4 (by omega) (by omega) 0 (by omega),
        hag.hd 4 (by omega) (by omega) 2 (by omega),hag.hu 3 (by omega) (by omega) 0 (by omega)]
      ring
  refine ⟨((splitSlots (fourthSlots m hm) y).1,v),hx.2,?_⟩
  unfold fourthQ
  rw [hv,←show ((splitSlots (fourthSlots m hm) y).1,(splitSlots (fourthSlots m hm) y).2)=splitSlots (fourthSlots m hm) y from rfl]
  rw [insertSlots_split]
  exact centeredAmbient_roundtrip (by omega) x hx.1

theorem fourthRawBad_thin (m:ℕ) (hm:4≤m) :
    HasThinCover (CodimTwo (ChartAmbient m)) (fourthRawBad m hm) := by
  apply transported_fourth ((fourthQ_smooth m hm).differentiable (by decide)) (fourthRawBad_cover m hm)
  have hd := splitRest_finrank (fourthSlots m hm) (fourthSlots_injective m hm)
  simpa [Module.finrank_prod,R4] using hd.symm

end
end MF01.General
