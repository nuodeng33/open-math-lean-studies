import FourthTransport
import RecursiveDependence
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def higherBase (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (p:SplitRest (higherSlots m i hi hm)) : CenteredData :=
  packedData m (insertSlots (higherSlots m i hi hm) (p,fun _=>0)).1

lemma higherBase_smooth (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) : CenteredSmooth (higherBase m i hi hm) := by
  let g : SplitRest (higherSlots m i hi hm)→(FreeIndex m→ℝ) :=
    fun p=>(insertSlots (higherSlots m i hi hm) (p,fun _=>0)).1
  have hg : ContDiff ℝ 1 g := contDiff_fst.comp
    ((insertSlots_smooth _).comp (contDiff_id.prodMk contDiff_const))
  have h := packedData_smooth m
  exact ⟨h.ha.comp hg,h.hb.comp hg,h.hlam.comp hg,fun _=>(h.hc _).comp hg,
    fun _ _=>(h.hu _ _).comp hg,fun _ _=>(h.hd _ _).comp hg,
    fun _=>(h.hr _).comp hg,fun _ _=>(h.hp _ _).comp hg⟩

def higherShift (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m)
    (p:SplitRest (higherSlots m i hi hm) × R3 × R3) : Fin 6→ℝ :=
  let b := higherBase m i hi hm p.1
  ![p.2.1 0,p.2.1 1,p.2.1 2,
    p.2.2 0+b.d i (i-2)*b.u (i-1) (i-3),
    p.2.2 1+b.d i (i-2)*b.u (i-1) 1,
    p.2.2 2+b.d i (i-2)*b.u (i-1) 0]

def higherQ (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m)
    (p:SplitRest (higherSlots m i hi hm) × R3 × R3) : ChartAmbient m :=
  centeredAmbientCompile m (insertSlots (higherSlots m i hi hm) (p.1,higherShift m i hi hm p))

theorem higherQ_smooth (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) : ContDiff ℝ 1 (higherQ m i hi hm) := by
  apply (centeredAmbientCompile_smooth m).comp
  apply (insertSlots_smooth _).comp
  apply ContDiff.prodMk contDiff_fst
  apply contDiff_pi.mpr
  intro k
  have h := higherBase_smooth m i hi hm
  fin_cases k
  · change ContDiff ℝ 1 (fun p : SplitRest (higherSlots m i hi hm) × R3 × R3=>p.2.1 0)
    exact (contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 0).comp (contDiff_fst.comp contDiff_snd)
  · change ContDiff ℝ 1 (fun p : SplitRest (higherSlots m i hi hm) × R3 × R3=>p.2.1 1)
    exact (contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 1).comp (contDiff_fst.comp contDiff_snd)
  · change ContDiff ℝ 1 (fun p : SplitRest (higherSlots m i hi hm) × R3 × R3=>p.2.1 2)
    exact (contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 2).comp (contDiff_fst.comp contDiff_snd)
  · exact ((contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 0).comp (contDiff_snd.comp contDiff_snd)).add
      (((h.hd i (i-2)).comp contDiff_fst).mul ((h.hu (i-1) (i-3)).comp contDiff_fst))
  · exact ((contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 1).comp (contDiff_snd.comp contDiff_snd)).add
      (((h.hd i (i-2)).comp contDiff_fst).mul ((h.hu (i-1) 1).comp contDiff_fst))
  · exact ((contDiff_apply ℝ (fun _ : Fin 3=>ℝ) 2).comp (contDiff_snd.comp contDiff_snd)).add
      (((h.hd i (i-2)).comp contDiff_fst).mul ((h.hu (i-1) 0).comp contDiff_fst))

lemma higherOff (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) {r k:ℕ}
    (hr:r<2*m+1) (hk:k<m+2) (hf:¬(r<2*m∧k=r/2+1))
    (hOff:(r≠2*(i-2)+1 ∧ r≠2*(i-1)+1) ∨ (k≠i-2 ∧ k≠2 ∧ k≠1)) :
    freeSlot m r k hr hk hf∉Set.range (higherSlots m i hi hm) := by
  rintro ⟨a,h⟩
  have hrow := congrArg (fun a:FreeIndex m=>a.val.val/(m+2)) h
  have hcol := congrArg (fun a:FreeIndex m=>a.val.val%(m+2)) h
  unfold higherSlots at hrow hcol
  rw [freeSlot_row,freeSlot_row] at hrow
  rw [freeSlot_col,freeSlot_col] at hcol
  rcases hOff with hOff|hOff <;> fin_cases a <;> norm_num at * <;> omega

lemma higherBase_slot_rest (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (y:ChartAmbient m) {r k:ℕ}
    (hr:r<2*m+1) (hk:k<m+2) (hf:¬(r<2*m∧k=r/2+1))
    (hrest:freeSlot m r k hr hk hf∉Set.range (higherSlots m i hi hm)) :
    slots m (fillFree m (insertSlots (higherSlots m i hi hm) ((splitSlots (higherSlots m i hi hm) y).1,fun _=>0)).1) r k =
      slots m (fillFree m y.1) r k := by
  rw [fillFree_slot hr hk hf,fillFree_slot hr hk hf]
  exact insertSlots_rest _ _ ⟨_,hrest⟩

lemma higherBase_u (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (y:ChartAmbient m)
    {j k:ℕ} (hj:3≤j) (hjm:j≤m) (hk:k<j-1) :
    (higherBase m i hi hm (splitSlots (higherSlots m i hi hm) y).1).u j k=(packedData m y.1).u j k := by
  unfold higherBase packedData
  apply higherBase_slot_rest m i hi hm y (by omega) (by omega) (by omega)
  exact higherOff m i hi hm _ _ _ (Or.inl ⟨by omega,by omega⟩)

lemma higherBase_d (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (y:ChartAmbient m)
    {j k:ℕ} (hj:3≤j) (hjm:j≤m) (hk:k<j-1)
    (hoff:(j≠i-1∧j≠i) ∨ (k≠i-3∧k≠1∧k≠0)) :
    (higherBase m i hi hm (splitSlots (higherSlots m i hi hm) y).1).d j k=(packedData m y.1).d j k := by
  unfold higherBase packedData
  apply higherBase_slot_rest m i hi hm y (by omega) (by omega) (by omega)
  apply higherOff
  rcases hoff with h|h
  · exact Or.inl ⟨by omega,by omega⟩
  · exact Or.inr ⟨by omega,by omega,by omega⟩

lemma higher_selected (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (y:ChartAmbient m) :
    (splitSlots (higherSlots m i hi hm) y).2 0=(packedData m y.1).d (i-1) (i-3) ∧
    (splitSlots (higherSlots m i hi hm) y).2 1=(packedData m y.1).d (i-1) 1 ∧
    (splitSlots (higherSlots m i hi hm) y).2 2=(packedData m y.1).d (i-1) 0 ∧
    (splitSlots (higherSlots m i hi hm) y).2 3=(packedData m y.1).d i (i-3) ∧
    (splitSlots (higherSlots m i hi hm) y).2 4=(packedData m y.1).d i 1 ∧
    (splitSlots (higherSlots m i hi hm) y).2 5=(packedData m y.1).d i 0 := by
  have hsub : i-1-1=i-2 := by omega
  have hsub' : i-3+1=i-2 := by omega
  refine ⟨?_,?_,?_,?_,?_,?_⟩
  all_goals
    simp only [splitSlots,higherSlots,packedData]
    try simp only [hsub,hsub']
    symm
    apply fillFree_slot

def higherUFeature (p:CenteredData) (i:ℕ) : R3 :=
  ![p.d (i-1) (i-3),p.d (i-1) 1,p.d (i-1) 0]
def higherVFeature (p:CenteredData) (i:ℕ) : R3 :=
  ![p.d i (i-3)-p.d i (i-2)*p.u (i-1) (i-3),
    p.d i 1-p.d i (i-2)*p.u (i-1) 1,
    p.d i 0-p.d i (i-2)*p.u (i-1) 0]

def higherSplitData (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (x:ChartAmbient m) :
    SplitRest (higherSlots m i hi hm) × R3 × R3 :=
  ((splitSlots (higherSlots m i hi hm) (centeredAmbientExtract m x)).1,
    higherUFeature (ambientExtractData m x.1) i,higherVFeature (ambientExtractData m x.1) i)

def higherBaseU (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (r:SplitRest (higherSlots m i hi hm)) : ℕ→ℕ→ℝ :=
  (higherBase m i hi hm r).u
def higherBaseD (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (r:SplitRest (higherSlots m i hi hm)) : ℕ→ℕ→ℝ :=
  (higherBase m i hi hm r).d
def higherBaseC1 (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (r:SplitRest (higherSlots m i hi hm)) (k:ℕ) : ℝ :=
  (higherBase m i hi hm r).d (i-1) k
def higherBaseC2 (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (r:SplitRest (higherSlots m i hi hm)) (k:ℕ) : ℝ :=
  (higherBase m i hi hm r).d i k-(higherBase m i hi hm r).d i (i-2)*(higherBase m i hi hm r).u (i-1) k

def higherDependence (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) : Set (SplitRest (higherSlots m i hi hm) × R3 × R3) :=
  recursiveDependence (higherBaseU m i hi hm) (higherBaseD m i hi hm)
    (higherBaseC1 m i hi hm) (higherBaseC2 m i hi hm) (i-3)

def higherRawBad (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) : Set (ChartAmbient m) :=
  {x | x∈chartDomain m ∧ higherSplitData m i hi hm x∈higherDependence m i hi hm}

theorem higherQ_split (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) (x:ChartAmbient m) (hx:x∈chartDomain m) :
    higherQ m i hi hm (higherSplitData m i hi hm x)=x := by
  let y := centeredAmbientExtract m x
  let p := ambientExtractData m x.1
  let q := packedData m y.1
  have hag : CenteredAgree m q p := packedData_pack_agree (by omega) p
  dsimp only [q] at hag
  let r := (splitSlots (higherSlots m i hi hm) y).1
  let b := higherBase m i hi hm r
  have hE : b.d i (i-2)=p.d i (i-2) := by
    unfold b r
    rw [higherBase_d m i hi hm y (by omega) hm (by omega) (Or.inr ⟨by omega,by omega,by omega⟩),
      hag.hd i (by omega) hm (i-2) (by omega)]
  have hU : ∀ k : ℕ, k < i-2 → b.u (i-1) k=p.u (i-1) k := by
    intro k hk
    unfold b r
    rw [higherBase_u m i hi hm y (by omega) (by omega) (by omega),
      hag.hu _ (by omega) (by omega) _ (by omega)]
  have hs := higher_selected m i hi hm y
  let u := higherUFeature p i
  let v := higherVFeature p i
  have hv : higherShift m i hi hm (r,u,v)=(splitSlots (higherSlots m i hi hm) y).2 := by
    funext a
    fin_cases a
    · change p.d (i-1) (i-3)=(splitSlots (higherSlots m i hi hm) y).2 0
      rw [hs.1,hag.hd _ (by omega) (by omega) _ (by omega)]
    · change p.d (i-1) 1=(splitSlots (higherSlots m i hi hm) y).2 1
      rw [hs.2.1,hag.hd _ (by omega) (by omega) _ (by omega)]
    · change p.d (i-1) 0=(splitSlots (higherSlots m i hi hm) y).2 2
      rw [hs.2.2.1,hag.hd _ (by omega) (by omega) _ (by omega)]
    · change p.d i (i-3)-p.d i (i-2)*p.u (i-1) (i-3)+b.d i (i-2)*b.u (i-1) (i-3)=
        (splitSlots (higherSlots m i hi hm) y).2 3
      rw [hs.2.2.2.1,hag.hd _ (by omega) hm _ (by omega),hE,hU _ (by omega)]
      ring
    · change p.d i 1-p.d i (i-2)*p.u (i-1) 1+b.d i (i-2)*b.u (i-1) 1=
        (splitSlots (higherSlots m i hi hm) y).2 4
      rw [hs.2.2.2.2.1,hag.hd _ (by omega) hm _ (by omega),hE,hU _ (by omega)]
      ring
    · change p.d i 0-p.d i (i-2)*p.u (i-1) 0+b.d i (i-2)*b.u (i-1) 0=
        (splitSlots (higherSlots m i hi hm) y).2 5
      rw [hs.2.2.2.2.2,hag.hd _ (by omega) hm _ (by omega),hE,hU _ (by omega)]
      ring
  unfold higherQ
  change centeredAmbientCompile m (insertSlots (higherSlots m i hi hm) (r,higherShift m i hi hm (r,u,v)))=x
  rw [hv]
  unfold r
  rw [←show ((splitSlots (higherSlots m i hi hm) y).1,(splitSlots (higherSlots m i hi hm) y).2)=
    splitSlots (higherSlots m i hi hm) y from rfl,insertSlots_split]
  exact centeredAmbient_roundtrip (by omega) x hx

theorem higherRawBad_thin (m i : ℕ) (hi : 5 ≤ i) (hm : i ≤ m) :
    HasThinCover (CodimTwo (ChartAmbient m)) (higherRawBad m i hi hm) := by
  have h := higherBase_smooth m i hi hm
  have hcover := recursive_dependence_cover (higherBaseU m i hi hm) (higherBaseD m i hi hm)
    (higherBaseC1 m i hi hm) (higherBaseC2 m i hi hm) (i-3) (by omega)
    h.hu h.hd (fun k=>h.hd (i-1) k)
    (fun k=>(h.hd i k).sub ((h.hd i (i-2)).mul (h.hu (i-1) k)))
  apply transport_thin ((higherQ_smooth m i hi hm).differentiable (by decide)) hcover
  · intro x hx
    exact ⟨higherSplitData m i hi hm x,hx.2,higherQ_split m i hi hm x hx.1⟩
  · have hdim := splitRest_finrank (higherSlots m i hi hm) (higherSlots_injective m i hi hm)
    calc
      _ = Module.finrank ℝ (SplitRest (higherSlots m i hi hm))+6 := by
        change Module.finrank ℝ (SplitRest (higherSlots m i hi hm) × R2 × R2)+2 = _
        rw [Module.finrank_prod,Module.finrank_prod]
        rw [show Module.finrank ℝ (R2 × R2)=4 by simp [R2,Module.finrank_prod]]
      _ = _ := hdim

end
end MF01.General
