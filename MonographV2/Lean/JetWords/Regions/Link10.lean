import JetWords.Regions.Link07
import JetWords.Regions.Link08
import JetWords.Regions.Link03
import JetWords.Regions.Link09
import JetWords.Regions.Link04
import JetWords.Regions.Link05
import SevenPhysicalPrefixWindow

-- SevenConeMode0Inverse.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem sevenMode0Inverse_check : ∀ i j:Fin 36, (∑ k, sevenMode0Bint i k*sevenMode0Cint k j)%1009 = if i=j then 1 else 0 := by
  intro i
  fin_cases i
  · exact sevenMode0InverseRow00
  · exact sevenMode0InverseRow01
  · exact sevenMode0InverseRow02
  · exact sevenMode0InverseRow03
  · exact sevenMode0InverseRow04
  · exact sevenMode0InverseRow05
  · exact sevenMode0InverseRow06
  · exact sevenMode0InverseRow07
  · exact sevenMode0InverseRow08
  · exact sevenMode0InverseRow09
  · exact sevenMode0InverseRow10
  · exact sevenMode0InverseRow11
  · exact sevenMode0InverseRow12
  · exact sevenMode0InverseRow13
  · exact sevenMode0InverseRow14
  · exact sevenMode0InverseRow15
  · exact sevenMode0InverseRow16
  · exact sevenMode0InverseRow17
  · exact sevenMode0InverseRow18
  · exact sevenMode0InverseRow19
  · exact sevenMode0InverseRow20
  · exact sevenMode0InverseRow21
  · exact sevenMode0InverseRow22
  · exact sevenMode0InverseRow23
  · exact sevenMode0InverseRow24
  · exact sevenMode0InverseRow25
  · exact sevenMode0InverseRow26
  · exact sevenMode0InverseRow27
  · exact sevenMode0InverseRow28
  · exact sevenMode0InverseRow29
  · exact sevenMode0InverseRow30
  · exact sevenMode0InverseRow31
  · exact sevenMode0InverseRow32
  · exact sevenMode0InverseRow33
  · exact sevenMode0InverseRow34
  · exact sevenMode0InverseRow35
theorem sevenMode0B_injective : Function.Injective sevenMode0Data.B0.mulVec := by
  change Function.Injective sevenMode0Breal.mulVec
  exact Matrix.mulVec_injective_of_det_ne_zero
    (dyadicMatrix_det_ne_zero sevenMode0Bint sevenMode0Cint sevenMode0Scale
      (by decide +kernel) sevenMode0Inverse_check)
#print axioms sevenMode0Inverse_check
#print axioms sevenMode0B_injective
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJoint.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 400000
attribute [local irreducible] originalPrefixBad37 originalPhysicalFailureSet originalPhysicalCellGood sevenTKBad originalHighT originalHighK originalHighGamma originalHighDelta physicalAnchorRadius physicalAnchorShift physicalAnchorDirection actualAnchorPartitionSet sevenTGrid sevenKGrid

/-- Actual certified physical failure, jointly measurable in the
original pair of low and high samples. -/
theorem physicalSampleFailure_measurable (a:Fin 37) (b:Bool) :
    MeasurableSet {p:SevenPhysicalSample | p.2∈originalPhysicalFailureSet
      (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p)} := by
  have he:{p:SevenPhysicalSample | p.2∈originalPhysicalFailureSet
      (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p)} =
     {p:SevenPhysicalSample | p.2∈sevenTKBad (physicalSampleRadius a p) (physicalSampleShift a b p)} \
       ⋃ n:Fin 24,⋃ k:Fin 288,{p:SevenPhysicalSample | p.2∈originalPhysicalCellGood
         (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p) n.val k.val} := by
    ext p
    unfold originalPhysicalFailureSet
    simp only [mem_ofPred_eq,mem_sdiff,mem_iUnion]
  rw [he]
  exact (physicalSampleHighBad_measurable a b).diff
    (MeasurableSet.iUnion (fun n:Fin 24=>MeasurableSet.iUnion (fun k:Fin 288=>physicalSampleCellGood_measurable a b n.val k.val)))

/-- Certified original measurable good physical set. It omits exactly
null high axes and original anchor ties; all remaining successful points
will be consumed by the real seven-product circuit proof. -/
def originalCertifiedGoodAt (a:Fin 37) (b:Bool) : Set SevenPhysicalSample :=
  {p | p.1∈actualAnchorPartitionSet (a,b) ∧
    p.2∉originalPhysicalFailureSet (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p) ∧
    ¬(p.2 0=0∨p.2 1=physicalSampleShift a b p*p.2 0)}

def originalCertifiedGood : Set SevenPhysicalSample :=
  ⋃ a:Fin 37,⋃ b:Bool, originalCertifiedGoodAt a b

theorem originalCertifiedGood_measurable : MeasurableSet originalCertifiedGood := by
  unfold originalCertifiedGood
  apply MeasurableSet.iUnion
  intro a
  apply MeasurableSet.iUnion
  intro b
  have hA : MeasurableSet {p:SevenPhysicalSample | p.1∈actualAnchorPartitionSet (a,b)} := by
    unfold actualAnchorPartitionSet
    exact measurable_fst (originalAnchorRegion_measurable originalSevenWeight a (actualAnchorSign b))
  have hF:=physicalSampleFailure_measurable a b
  have hZ0 : MeasurableSet {p:SevenPhysicalSample | p.2 0=0} :=
    measurableSet_eq_fun sampleHigh0_measurable measurable_const
  have hZ:= hZ0.union
    (measurableSet_eq_fun sampleHigh1_measurable ((physicalSampleShift_measurable a b).mul sampleHigh0_measurable))
  unfold originalCertifiedGoodAt
  exact hA.inter (hF.compl.inter hZ.compl)

#print axioms physicalSampleHighBad_measurable
#print axioms physicalSampleCellGood_measurable
#print axioms physicalSampleFailure_measurable
#print axioms originalCertifiedGood_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureLocalFin.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 100000
attribute [local irreducible] originalPrefixBad37 actualTKFamily originalPhysicalFailureFn originalPhysicalCellGood sevenTKChart sevenTGrid sevenKGrid sevenSign actualTKCellFamilyIndicator

theorem originalPhysicalFailureFn_local_fin (R c:ℝ) (hR:0<R) (z:Fin 37→ℝ)
    (g d:Fin 2) (i:Fin 24) (j:Fin 288) (t κ:ℝ)
    (ht:t∈Ioc (sevenTGrid i.val) (sevenTGrid (i.val+1)))
    (hk:κ∈Ioc (sevenKGrid j.val) (sevenKGrid (j.val+1))) :
    originalPhysicalFailureFn R c z (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]) ≤
       actualTKCellFamilyIndicator i.val j.val (sevenSign g) (sevenSign d) ((t,κ),z) := by
  exact originalPhysicalFailureFn_le_cell_indicator R c z
    (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ])
    i j (sevenSign g) (sevenSign d) t κ
    (originalPhysicalCellGood_of_chart R c hR z g d i.val j.val t κ ht hk)

#print axioms originalPhysicalFailureFn_local_fin
end
end ChapterSixVolume
end

-- SevenConeMode0PhysicalRows.lean
section
open Polynomial MultiplicationBudget Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

/-- Exactly the central ADJOINT-CONE-44 numerical row obligation remains
after original inverse, positive margins and external coordinate bounds.
The target is the original seven-gate polynomial, not a weaker residual. -/
theorem sevenMode0Computes_from_normalized_rows (c γ Ω :ℝ) (b:Fin 45→ℝ)
    (hΩ:Ω≠0)
    (htop:b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hb:∀ j:Fin 36,
      |b ⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩|≤
        (sevenConeC*|Ω|)^coneWeight (sevenGraphActiveIndex j))
    (hγ:γ^2≤(sevenConeC*|Ω|)^3)
    (hcγ:|c*γ^2|≤(sevenConeC*|Ω|)^4)
    (hn:∀ v:SevenConeJoin,(∀ j,|v j|≤1)→∀ i:Fin 36,
      |(sevenMode0Data.B0.mulVec (sevenConeBoxRoot sevenMode0Data
          (sevenConeNormalizedPoint sevenMode0Data v))) i-
        sevenMode0Data.r i*leftPart (m:=36) (n:=38) v i|<sevenMode0Data.r i):
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b):=by
  have hm (w:SevenConeJoin)
      (hw:w∈RealBox (sevenConeBoxLo sevenMode0Data) (sevenConeBoxHi sevenMode0Data)) :=
    sevenConeBox_affine_margins sevenMode0Data sevenMode0_affine_margin.1
      sevenMode0_affine_margin.2.1 sevenMode0_affine_margin.2.2 w hw
  have hext := sevenConeBox_required_from_weight sevenMode0Data c γ Ω b
    (show sevenMode0Data.p=0 from rfl) sevenMode0_e_exact hΩ
    (fun w hw=>(hm w hw).2.1) hb hγ hcγ
  apply sevenConeCheckedJointComputes sevenMode0Data c γ Ω b hΩ htop
    sevenMode0B_injective sevenMode0_r_pos sevenMode0_e_pos
    (sevenConeBox_rows_from_normalized sevenMode0Data sevenMode0_r_pos sevenMode0_e_pos hn)
    hext (fun w hw=>(hm w hw).1) (fun w hw=>(sevenMode0_guard_pos w hw).ne')
  intro w hw
  have h21:=sevenConeGraphInputActual (sevenConeBoxInput sevenMode0Data w)
    (evalGraphReal sevenConeOps (sevenConeBoxInput sevenMode0Data w))
    (evalGraphReal_realizes _ _ sevenConeGraphTopological) (21:Fin 75)
  change evalGraphReal sevenConeOps (sevenConeBoxInput sevenMode0Data w) 21 =
    sevenConeBoxInput sevenMode0Data w 21 at h21
  rw [h21]
  exact (hm w hw).2.2

#print axioms sevenMode0Computes_from_normalized_rows
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailure.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 160000
attribute [local irreducible] originalPrefixBad37 actualTKFamily originalPhysicalFailureFn originalPhysicalFailureSet originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta sevenTKBad sevenTKChart sevenTGrid sevenKGrid sevenSign actualTKCellFamilyIndicator

theorem originalPhysicalFailureFn_local (R c:ℝ) (hR:0<R) (z:Fin 37→ℝ)
    (g d:Fin 2) (n:ℕ) (hn:n∈Finset.range 24) (k:ℕ) (hkidx:k∈Finset.range 288)
    (t κ:ℝ) (ht:t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)))
    (hk:κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1))) :
    originalPhysicalFailureFn R c z (sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]) ≤
       actualTKCellFamilyIndicator n k (sevenSign g) (sevenSign d) ((t,κ),z) := by
  let i : Fin 24 := ⟨n,Finset.mem_range.mp hn⟩
  let j : Fin 288 := ⟨k,Finset.mem_range.mp hkidx⟩
  exact originalPhysicalFailureFn_local_fin R c hR z g d i j t κ ht hk


#print axioms originalPhysicalFailureFn_local
end
end ChapterSixVolume
end

-- SevenPhysicalWindowSlots.lean
section
open Polynomial MultiplicationBudget
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Full translated coefficients, including the four unrestricted low
raw coefficients; the original odd polynomial includes gamma and Delta. -/
def sevenPhysicalEvenBlock (y:ℕ → ℝ) (c:ℝ):Polynomial ℝ:=
  sevenTranslatedBlock 20 (fun i=>y (2*i)) 1 c 0

def sevenPhysicalOddBlock (y:ℕ → ℝ) (c γ Δ:ℝ):Polynomial ℝ:=
  sevenTranslatedBlock 18 (fun i=>y (2*i+1)) γ c Δ

def sevenPhysicalSlot (y:ℕ → ℝ) (c γ Δ:ℝ) (k:ℕ):ℝ:=
  if k%2=0 then (sevenPhysicalEvenBlock y c).coeff (k/2)
  else (sevenPhysicalOddBlock y c γ Δ).coeff (k/2)/γ

def sevenPhysicalSlots (y:ℕ → ℝ) (c γ Δ:ℝ):Fin 45 → ℝ:=
  fun k=>sevenPhysicalSlot y c γ Δ k.val

theorem sevenTranslatedBlock_high_coeff (D i:ℕ) (v:ℕ → ℝ) (a c δ:ℝ)
    (hi : D < i):
    (sevenTranslatedBlock D v a c δ).coeff i=
      (a*(D+2:ℕ)*c+δ)*((-c)^(D+1-i)*(Nat.choose (D+1) i:ℝ))+
        a*((-c)^(D+2-i)*(Nat.choose (D+2) i:ℝ)):=by
  simp only [sevenTranslatedBlock,coeff_add,finsetSum_coeff,coeff_C_mul,coeff_X_add_C_pow]
  have hz:(∑ l∈Finset.range (D+1),v l*((-c)^(l-i)*(Nat.choose l i:ℝ)))=0:=by
    apply Finset.sum_eq_zero
    intro l hl
    have hli : l < i := by have :=Finset.mem_range.mp hl;omega
    rw [Nat.choose_eq_zero_of_lt hli]
    simp
  rw [hz,zero_add]

theorem sevenPhysicalSlots_top (y:ℕ → ℝ) (c γ Δ:ℝ) (hγ:γ≠0):
    sevenPhysicalSlots y c γ Δ 44=1 ∧ sevenPhysicalSlots y c γ Δ 43=0 ∧
    sevenPhysicalSlots y c γ Δ 42=0 ∧ sevenPhysicalSlots y c γ Δ 41=1 ∧
    sevenPhysicalSlots y c γ Δ 39=Δ/γ:=by
  have hE22:(sevenPhysicalEvenBlock y c).coeff 22=1:=by
    unfold sevenPhysicalEvenBlock
    rw [sevenTranslatedBlock_high_coeff 20 22 _ 1 c 0 (by decide)]
    norm_num
  have hE21:(sevenPhysicalEvenBlock y c).coeff 21=0:=by
    unfold sevenPhysicalEvenBlock
    rw [sevenTranslatedBlock_high_coeff 20 21 _ 1 c 0 (by decide)]
    norm_num
    ring
  have hO21:(sevenPhysicalOddBlock y c γ Δ).coeff 21=0:=by
    unfold sevenPhysicalOddBlock
    rw [sevenTranslatedBlock_high_coeff 18 21 _ γ c Δ (by decide)]
    rw [Nat.choose_eq_zero_of_lt (show 19 < 21 by decide),
      Nat.choose_eq_zero_of_lt (show 20 < 21 by decide)]
    norm_num
  have hO20:(sevenPhysicalOddBlock y c γ Δ).coeff 20=γ:=by
    unfold sevenPhysicalOddBlock
    rw [sevenTranslatedBlock_high_coeff 18 20 _ γ c Δ (by decide)]
    norm_num
  have hO19:(sevenPhysicalOddBlock y c γ Δ).coeff 19=Δ:=by
    unfold sevenPhysicalOddBlock
    rw [sevenTranslatedBlock_high_coeff 18 19 _ γ c Δ (by decide)]
    norm_num
    ring
  change (sevenPhysicalEvenBlock y c).coeff 22=1 ∧
    (sevenPhysicalOddBlock y c γ Δ).coeff 21/γ=0 ∧
    (sevenPhysicalEvenBlock y c).coeff 21=0 ∧
    (sevenPhysicalOddBlock y c γ Δ).coeff 20/γ=1 ∧
    (sevenPhysicalOddBlock y c γ Δ).coeff 19/γ=Δ/γ
  exact ⟨hE22,by rw [hO21,zero_div],hE21,by rw [hO20,div_self hγ],by rw [hO19]⟩

private theorem sevenPhysicalSlots_mem (j:ℕ):j∈slots ↔ j=3 ∨ (5≤j ∧ j≤40 ∧ j≠39):=by
  simp [slots]
  omega

private theorem sevenPhysicalHigher_mem (j l:ℕ) (hj:j∈slots)
    (hl:l∈sevenHigherRows (D j) (j/2)):
    2*l+j%2∈slots:=by
  rw [sevenPhysicalSlots_mem] at hj ⊢
  have hh:=Finset.mem_range.mp (Finset.mem_filter.mp hl).1
  have hlt:=(Finset.mem_filter.mp hl).2
  unfold D at hh
  split at hh <;> omega

/-- Every active original row depends only on the 36 exposed coordinates,
not on the four arbitrary lower raw coefficients. -/
theorem sevenPhysicalActiveSlot_congr (y z:ℕ → ℝ) (c γ Δ:ℝ)
    (he:∀ j∈slots,y j=z j) (j:ℕ) (hj:j∈slots):
    sevenPhysicalSlot y c γ Δ j=
      (sevenActualBlock z c γ Δ j).coeff (j/2)/(if j%2=0 then 1 else γ):=by
  have hcoef (x:ℕ → ℝ):
      sevenPhysicalSlot x c γ Δ j=
       (sevenActualBlock x c γ Δ j).coeff (j/2)/(if j%2=0 then 1 else γ):=by
    by_cases hp:j%2=0
    · simp [sevenPhysicalSlot,sevenActualBlock,D,sevenPhysicalEvenBlock,hp]
    · have hp1:j%2=1:=by omega
      simp [sevenPhysicalSlot,sevenActualBlock,D,sevenPhysicalOddBlock,hp1]
  rw [hcoef y,sevenActualBlock_coeff _ _ _ _ _ hj,
    sevenActualBlock_coeff _ _ _ _ _ hj,he j hj]
  have hsh:sevenActualShift y c γ Δ j=sevenActualShift z c γ Δ j:=by
    unfold sevenActualShift sevenTranslatedShift
    have hs:(∑ l∈sevenHigherRows (D j) (j/2),
      y (2*l+j%2)*(Nat.choose l (j/2):ℝ)*(-c)^(l-j/2))=
      ∑ l∈sevenHigherRows (D j) (j/2),
      z (2*l+j%2)*(Nat.choose l (j/2):ℝ)*(-c)^(l-j/2):=by
      apply Finset.sum_congr rfl
      intro l hl
      rw [he _ (sevenPhysicalHigher_mem j l hj hl)]
    rw [hs]
  rw [hsh]

theorem sevenPhysicalActiveIndex_mem (j:Fin 36):sevenGraphActiveIndex j∈slots:=by
  fin_cases j <;> decide +kernel

theorem sevenPhysicalWeight_eq (j:ℕ):coneWeight j=e j:=by
  unfold coneWeight e D
  split <;> omega

/-- The actual normalized prefix event supplies precisely the original
box-0 translated window, including both physical extra coordinates. -/
theorem sevenPhysicalWindow_coneGuards (n k:ℕ) (c γ Δ q t κ:ℝ)
    (hn:0<n) (ht0:0<t) (ht:t≤(A:ℝ)*n/B)
    (hk:(k:ℝ)/2880≤κ) (hκ:0<κ) (hq0:0≤q) (hq:q≤1)
    (hc:|c|=q/22) (hγ:|γ|=t^2) (hΔ:|Δ|=t*κ)
    (z:Fin 36→ℝ) (hz:z∈actualFinPrefixGood n k c γ Δ)
    (y:ℕ → ℝ) (hy:∀ j∈slots,y j=actualPhysicalPrefixRows z j):
    let Ω:=Δ/γ
    let b:=sevenPhysicalSlots y c γ Δ
    Ω≠0 ∧
    (b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω) ∧
    (∀ j:Fin 36,|b ⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩|≤
      (sevenConeC*|Ω|)^coneWeight (sevenGraphActiveIndex j)) ∧
    γ^2≤(sevenConeC*|Ω|)^3 ∧ |c*γ^2|≤(sevenConeC*|Ω|)^4:=by
  dsimp only
  have hγ0:γ≠0:=by
    intro h
    rw [h,abs_zero] at hγ
    nlinarith
  have hΔ0:Δ≠0:=by
    intro h
    rw [h,abs_zero] at hΔ
    linarith [mul_pos ht0 hκ]
  have hΩ:|Δ/γ|=κ/t:=by
    rw [abs_div,hΔ,hγ]
    field_simp [ht0.ne']
  have hbase:sevenConeC*|Δ/γ|=((1123/100:ℝ)*κ)/t:=by
    rw [hΩ,sevenConeC]
    ring
  obtain ⟨hwindow,h7,h8⟩:=actualPhysicalPrefix_coneWindow n k c γ Δ q t κ
    hn ht0 ht hk hq0 hq hγ z hz
  refine ⟨div_ne_zero hΔ0 hγ0,sevenPhysicalSlots_top y c γ Δ hγ0,?_,?_,?_⟩
  · intro j
    have hj:=sevenPhysicalActiveIndex_mem j
    change |sevenPhysicalSlot y c γ Δ (sevenGraphActiveIndex j)|≤_
    rw [sevenPhysicalActiveSlot_congr y (actualPhysicalPrefixRows z) c γ Δ hy _ hj,
      hbase,sevenPhysicalWeight_eq]
    exact hwindow _ hj
  · rw [hbase,div_pow]
    apply (le_div_iff₀ (pow_pos ht0 3)).2
    have he:γ^2=t^4:=by rw [←sq_abs,hγ]; ring
    rw [he]
    calc
      t^4*t^3=t^7:=by ring
      _≤_:=h7
  · rw [abs_mul,abs_of_nonneg (sq_nonneg γ),hc,hbase,div_pow]
    apply (le_div_iff₀ (pow_pos ht0 4)).2
    have he:γ^2=t^4:=by rw [←sq_abs,hγ]; ring
    rw [he]
    calc
      q/22*t^4*t^4=q*t^8/22:=by ring
      _≤_:=h8

#print axioms sevenPhysicalWindow_coneGuards
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureTotalBase.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000
local instance certifiedFailureDecidable (p:Prop) : Decidable p:=Classical.propDecidable p

/-- Actual physical failure indicator assembled from the 74 real disjoint
original signed anchor charts. The omitted tie set is already null. -/
def certifiedPhysicalFailureTotal (y:Fin 37→ℝ) (u:Fin 2→ℝ) : ℝ≥0∞ :=
  ∑ p:Fin 37×Bool,if y∈actualAnchorPartitionSet p then
    originalPhysicalFailureFn (physicalAnchorRadius p.1 y) (physicalAnchorShift p.1 p.2 y)
      (physicalAnchorDirection p.1 p.2 y) u else 0

/-- On the actual unique maximizing chart this is exactly the original
physical prefix failure, so the disjoint chart sum has no overcount. -/
theorem certifiedPhysicalFailureTotal_eq (a:Fin 37) (b:Bool) (y:Fin 37→ℝ) (u:Fin 2→ℝ)
    (hy:y∈actualAnchorPartitionSet (a,b)) :
    certifiedPhysicalFailureTotal y u =
      originalPhysicalFailureFn (physicalAnchorRadius a y) (physicalAnchorShift a b y)
        (physicalAnchorDirection a b y) u := by
  unfold certifiedPhysicalFailureTotal
  rw [Finset.sum_eq_single (a,b)]
  · rw [ite_eq_left hy]
  · intro p _ hp
    have hd:Disjoint (actualAnchorPartitionSet p) (actualAnchorPartitionSet (a,b)):=
      actualAnchorPartition_disjoint hp
    have hn:y∉actualAnchorPartitionSet p:=fun h=>(Set.disjoint_left.mp hd h hy)
    rw [ite_eq_right hn]
  · simp

theorem certifiedPhysicalFailureTotal_measurable_high (y:Fin 37→ℝ) :
    Measurable (certifiedPhysicalFailureTotal y) := by
  unfold certifiedPhysicalFailureTotal
  apply Finset.measurable_sum
  intro p _
  by_cases h:y∈actualAnchorPartitionSet p
  · simp only [h,ite_true]
    exact originalPhysicalFailureFn_measurable _ _ _
  · simp only [h,ite_false]
    exact measurable_const

#print axioms certifiedPhysicalFailureTotal_eq
#print axioms certifiedPhysicalFailureTotal_measurable_high
end
end ChapterSixVolume
end
