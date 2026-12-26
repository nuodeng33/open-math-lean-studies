import CenteredAmbient
open Set Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

variable {E:Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma smoothWire (X₀:E→Poly) (c:E→ℕ→ℕ→ℝ) (hX:CoeffSmooth X₀)
    (hc:∀r i,ContDiff ℝ 1 (fun x=>c x r i)) (j i:ℕ) :
    CoeffSmooth (fun x=>wire (X₀ x) (weights (c x)) j i) := by
  induction j generalizing i with
  | zero =>
    simp only [wire]
    split
    · exact coeffSmooth_const _
    · exact hX
  | succ j ih =>
    simp only [wire]
    split
    · apply coeffSmooth_mul
      all_goals
        unfold line
        apply coeffSmooth_sum
        intro k _
        exact coeffSmooth_mul (coeffSmooth_C (hc _ _)) (ih k)
    · exact ih i

def ambientSlots (m:ℕ) (x:FreeIndex m→ℝ) := slots m (fillFree m x)

lemma ambientSlots_smooth (m r i:ℕ) :
    ContDiff ℝ 1 (fun x:FreeIndex m→ℝ=>ambientSlots m x r i) := (packedData_smooth m).hp r i

def ambientCenter (m:ℕ) (x:FreeIndex m→ℝ) : ℝ :=
  (wire X (weights (ambientSlots m x)) 2 3).coeff 3/4

lemma ambientCenter_smooth (m:ℕ) :
    ContDiff ℝ 1 (ambientCenter m) :=
  ((smoothWire (fun _ : FreeIndex m→ℝ=> (X:Poly)) (ambientSlots m)
      (coeffSmooth_const _) (ambientSlots_smooth m) 2 3) 3).div_const 4

def ambientShiftedLine (m:ℕ) (x:FreeIndex m→ℝ) (j r:ℕ) : Poly :=
  line j (wire (X+C (-ambientCenter m x)) (weights (ambientSlots m x)) j)
    (weights (ambientSlots m x) r)

lemma ambientShiftedLine_smooth (m j r:ℕ) :
    CoeffSmooth (fun x:FreeIndex m→ℝ=>ambientShiftedLine m x j r) := by
  unfold ambientShiftedLine line
  apply coeffSmooth_sum
  intro i _
  exact coeffSmooth_mul (coeffSmooth_C (ambientSlots_smooth m r i))
    (smoothWire _ _ (coeffSmooth_add (coeffSmooth_const X) (coeffSmooth_C (ambientCenter_smooth m).neg))
      (ambientSlots_smooth m) j i)

def ambientExtractData (m:ℕ) (x:FreeIndex m→ℝ) : CenteredData where
  a := ambientCenter m x
  b := (ambientShiftedLine m x 1 2).coeff 1
  lambda := ambientSlots m x (2*m) (m+1)
  c := fun r=>(ambientShiftedLine m x (r/2) r).coeff 0
  u := fun j i=>((ambientShiftedLine m x (j-1) (2*(j-1))).coeff (2^i)+
    (ambientShiftedLine m x (j-1) (2*(j-1)+1)).coeff (2^i))/2
  d := fun j i=>((ambientShiftedLine m x (j-1) (2*(j-1))).coeff (2^i)-
    (ambientShiftedLine m x (j-1) (2*(j-1)+1)).coeff (2^i))/2
  read := fun i=>if i=0 then (ambientShiftedLine m x m (2*m)).coeff 0
    else (ambientShiftedLine m x m (2*m)).coeff (2^(i-1))
  pad := ambientSlots m x

theorem ambientExtractData_smooth (m:ℕ) : CenteredSmooth (ambientExtractData m) := by
  refine ⟨ambientCenter_smooth m,(ambientShiftedLine_smooth m _ _) _,ambientSlots_smooth m _ _,
    fun _=>(ambientShiftedLine_smooth m _ _) _,?_,?_,?_,ambientSlots_smooth m⟩
  · intro j i
    exact (((ambientShiftedLine_smooth m _ _) _).add ((ambientShiftedLine_smooth m _ _) _)).div_const 2
  · intro j i
    exact (((ambientShiftedLine_smooth m _ _) _).sub ((ambientShiftedLine_smooth m _ _) _)).div_const 2
  · intro i
    change ContDiff ℝ 1 (fun x : FreeIndex m→ℝ => if i=0 then (ambientShiftedLine m x m (2*m)).coeff 0 else (ambientShiftedLine m x m (2*m)).coeff (2^(i-1)))
    split <;> exact (ambientShiftedLine_smooth m _ _) _

lemma ambientSlots_matches {m:ℕ} (z:NormalizedSource m) :
    ambientSlots m (normalizedFreeEquiv m z).val=slots m z.val := by
  unfold ambientSlots
  rw [fillFree_normalized]

lemma ambientCenter_matches {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    ambientCenter m (normalizedFreeEquiv m z).val=actualCenter z := by
  unfold ambientCenter
  rw [ambientSlots_matches,actualCenter_quartic z hm]

lemma ambientShiftedLine_matches {m:ℕ} (z:NormalizedSource m) (hm:2≤m) (j r:ℕ) :
    ambientShiftedLine m (normalizedFreeEquiv m z).val j r=shiftedLine z (actualCenter z) j r := by
  unfold ambientShiftedLine shiftedLine
  rw [ambientCenter_matches z hm,ambientSlots_matches]
  symm
  change (compRingHom (X+C (-actualCenter z))) (line j (wire X (weights (slots m z.val)) j)
    (weights (slots m z.val) r)) = _
  rw [line_map,wire_map]
  simp only [coe_compRingHom_apply,X_comp,weights,row,C_comp]
  rfl

theorem ambientExtractData_matches {m:ℕ} (z:NormalizedSource m) (hm:2≤m) :
    ambientExtractData m (normalizedFreeEquiv m z).val=centerExtract z := by
  unfold ambientExtractData centerExtract
  simp only [ambientCenter_matches z hm,ambientShiftedLine_matches z hm,ambientSlots_matches]
  congr 1
  · rw [←normalized_readout_top z]
    rfl

lemma packedRows_smooth {F:E→CenteredData} (h:CenteredSmooth F) (m r i:ℕ) :
    ContDiff ℝ 1 (fun x=>packedRows (F x) m r i) := by
  unfold packedRows
  split
  · split
    · exact h.hc _
    · split
      · exact contDiff_const
      · split
        · split
          · exact h.ha
          · split
            · exact h.hb
            · split
              · exact h.hu _ _
              · exact h.hd _ _
        · exact h.hp _ _
  · split
    · exact h.hlam
    · exact h.hr _

theorem packCentered_smooth {F:E→CenteredData} (h:CenteredSmooth F) (m:ℕ) :
    ContDiff ℝ 1 (fun x=>packCentered m (F x)) := by
  apply contDiff_pi.mpr
  intro k
  exact packedRows_smooth h m (k.val.val/(m+2)) (k.val.val%(m+2))

def centeredAmbientExtract (m:ℕ) (x:ChartAmbient m) : ChartAmbient m :=
  (packCentered m (ambientExtractData m x.1),x.2)

theorem centeredAmbientExtract_smooth (m:ℕ) : ContDiff ℝ 1 (centeredAmbientExtract m) :=
  ((packCentered_smooth (ambientExtractData_smooth m) m).comp contDiff_fst).prodMk contDiff_snd

theorem centeredAmbient_roundtrip {m:ℕ} (hm:2≤m) (x:ChartAmbient m) (hx:x∈chartDomain m) :
    centeredAmbientCompile m (centeredAmbientExtract m x)=x := by
  let z : NormalizedSource m := (normalizedFreeEquiv m).symm ⟨x.1,hx.1⟩
  have hz : (normalizedFreeEquiv m z).val=x.1 := congrArg Subtype.val
    ((normalizedFreeEquiv m).apply_symm_apply ⟨x.1,hx.1⟩)
  apply Prod.ext
  · funext k
    change (packedData m (packCentered m (ambientExtractData m x.1))).compile m k.val=x.1 k
    rw [←hz,ambientExtractData_matches z hm,packed_compile_extract z hm]
    rfl
  · rfl

end
end MF01.General
