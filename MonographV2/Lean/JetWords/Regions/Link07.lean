import JetWords.Regions.Link05
import JetWords.Regions.Link02
import JetWords.Regions.Identity12
import SixTauGraphContinuous
import JetWords.Regions.Link06

-- SevenCentralEndpointMargin.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000

/-- Original endpoint windows recompute p,e at the fixed s0/s1 but
keep the same translation r and the same original L0. Recentring the
affine point here changes neither the actual x nor residual. -/
def sevenCentralEndpointBox (d:SevenConeBoxData) (p e:Fin 38 → ℝ):SevenConeBoxData:=
  {d with
    x0:=fun i=>d.x0 i+∑ j:Fin 38,d.L0 i j*(p j-d.p j)
    p:=p
    e:=e}

theorem sevenCentralEndpointBox_point_eq (d:SevenConeBoxData) (p e:Fin 38 → ℝ)
    (w:SevenConeJoin) (i:Fin 37):
    sevenConePoint (sevenCentralEndpointBox d p e) w i=sevenConePoint d w i:=by
  unfold sevenConePoint sevenCentralEndpointBox
  simp only
  have hs:(∑ j:Fin 38,d.L0 i j*(p j-d.p j))+
      ∑ j:Fin 38,d.L0 i j*(rightPart (m:=36) (n:=38) w j-p j)=
      ∑ j:Fin 38,d.L0 i j*(rightPart (m:=36) (n:=38) w j-d.p j):=by
    rw [←Finset.sum_add_distrib]
    apply Finset.sum_congr rfl
    intro j _
    ring
  linear_combination hs

theorem sevenCentralEndpointBox_mem (d:SevenConeBoxData) (p e:Fin 38 → ℝ)
    (w:SevenConeJoin)
    (hz:∀ i:Fin 36,-d.r i ≤ leftPart (m:=36) (n:=38) w i ∧
      leftPart (m:=36) (n:=38) w i ≤ d.r i)
    (ht:∀ j:Fin 38,p j-e j ≤ rightPart (m:=36) (n:=38) w j ∧
      rightPart (m:=36) (n:=38) w j ≤ p j+e j):
    w∈RealBox (sevenConeBoxLo (sevenCentralEndpointBox d p e))
      (sevenConeBoxHi (sevenCentralEndpointBox d p e)):=by
  constructor
  · intro i
    refine @Fin.addCases 36 38 (fun i=>sevenConeBoxLo
      (sevenCentralEndpointBox d p e) i ≤ w i) ?_ ?_ i
    · intro j
      simpa only [sevenConeBoxLo,sevenCentralEndpointBox,normalized_pack_left,leftPart] using (hz j).1
    · intro j
      simpa only [sevenConeBoxLo,sevenCentralEndpointBox,normalized_pack_right,rightPart] using (ht j).1
  · intro i
    refine @Fin.addCases 36 38 (fun i=>w i ≤ sevenConeBoxHi
      (sevenCentralEndpointBox d p e) i) ?_ ?_ i
    · intro j
      simpa only [sevenConeBoxHi,sevenCentralEndpointBox,normalized_pack_left,leftPart] using (hz j).2
    · intro j
      simpa only [sevenConeBoxHi,sevenCentralEndpointBox,normalized_pack_right,rightPart] using (ht j).2

/-- Exactly the original signed affine s0 and s1 tests. The numerical
conditions involve only original V0, L0, z radii and side-specific
external window, with no assumption on intermediate a=x5. -/
theorem sevenCentralEndpointMargin (d:SevenConeBoxData) (p e:Fin 38 → ℝ)
    (w:SevenConeJoin) (s:ℝ)
    (hz:∀ i:Fin 36,-d.r i ≤ leftPart (m:=36) (n:=38) w i ∧
      leftPart (m:=36) (n:=38) w i ≤ d.r i)
    (ht:∀ j:Fin 38,p j-e j ≤ rightPart (m:=36) (n:=38) w j ∧
      rightPart (m:=36) (n:=38) w j ≤ p j+e j):
    let d':=sevenCentralEndpointBox d p e
    (sevenConePointWidth d' 5<d'.x0 5-s^3 → s^3<sevenConePoint d w 5)∧
    (sevenConePointWidth d' 5<s^3-d'.x0 5 → sevenConePoint d w 5<s^3):=by
  intro d'
  have hw: w∈RealBox (sevenConeBoxLo d') (sevenConeBoxHi d'):=
    sevenCentralEndpointBox_mem d p e w hz ht
  have hh:=abs_le.mp (sevenConePoint_width d' w hw (5:Fin 37))
  have he:sevenConePoint d' w 5=sevenConePoint d w 5:=
    sevenCentralEndpointBox_point_eq d p e w 5
  rw [he] at hh
  exact ⟨fun h=>by linarith [hh.1],fun h=>by linarith [hh.2]⟩

#print axioms sevenCentralEndpointMargin
end
end ChapterSixVolume
end

-- SevenCentralPhysicalInput.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- The actual central certificate affine coordinates x=x0+V0 z+L0(omega-p),
and original graph external input F_r omega. The independent box always
contains z and omega, not raw theta. -/
def sevenCentralRawInput (d:SevenConeBoxData) (r:ℝ) (w:SevenConeJoin) (i:ℕ):ℝ:=
  if h:i<37 then sevenConePoint d w ⟨i,h⟩
  else if h':i<75 then (sevenCentralF r).mulVec (rightPart (m:=36) (n:=38) w)
    ⟨i-37,by omega⟩ else 0

theorem sevenCentralRawInput_external (d:SevenConeBoxData) (r:ℝ) (w:SevenConeJoin) (j:Fin 38):
    sevenCentralRawInput d r w (j.val+37)=
      (sevenCentralF r).mulVec (rightPart (m:=36) (n:=38) w) j:=by
  have h:¬j.val+37<37:=by omega
  have h':j.val+37<75:=by omega
  simp [sevenCentralRawInput,h,h']

theorem sevenCentralRawInput_continuous (d:SevenConeBoxData) (r:ℝ) (i:ℕ):
    Continuous (fun w=>sevenCentralRawInput d r w i):=by
  by_cases h:i<37
  · simp only [sevenCentralRawInput,dite_eq_left h]
    exact sevenConePoint_continuous _ _
  · by_cases h':i<75
    · simp only [sevenCentralRawInput,dite_eq_right h,dite_eq_left h']
      change Continuous (fun w:SevenConeJoin=>
        ∑ j:Fin 38,sevenCentralF r ⟨i-37,by omega⟩ j*rightPart (m:=36) (n:=38) w j)
      apply continuous_finsetSum
      intro j _
      exact continuous_const.mul (continuous_apply (Fin.natAdd 36 j))
    · simp only [sevenCentralRawInput,dite_eq_right h,dite_eq_right h']
      exact continuous_const

def sevenCentralRawRoot (d:SevenConeBoxData) (r:ℝ) (w:SevenConeJoin) (i:Fin 36):ℝ:=
  evalGraphReal sevenCubeOps (sevenCentralRawInput d r w) (sevenCubeEnds[i.val]!)

theorem sevenCentralRawRoot_continuous (d:SevenConeBoxData) (r:ℝ):
    Continuous (sevenCentralRawRoot d r):=by
  apply continuous_pi
  intro i
  exact evalGraphReal_continuous sevenCubeOps (sevenCentralRawInput d r)
    (sevenCentralRawInput_continuous d r) (sevenCubeEnds[i.val]!)

def sevenCentralActualPoint (r c Ω:ℝ) (b:Fin 45 → ℝ) (w:SevenCentralJoin):SevenConeJoin:=
  pack (leftPart (m:=36) (n:=1) w)
    (sevenCentralOmegaTarget r c Ω b (sevenCentralScaleCoord w))

theorem sevenCentralActualPoint_continuous (r c Ω:ℝ) (b:Fin 45 → ℝ):
    Continuous (sevenCentralActualPoint r c Ω b):=by
  apply continuous_pi
  intro i
  refine @Fin.addCases 36 38
    (fun i=>Continuous (fun w=>sevenCentralActualPoint r c Ω b w i)) ?_ ?_ i
  · intro j
    simp only [sevenCentralActualPoint,pack,Fin.addCases_left,leftPart]
    exact continuous_apply _
  · intro j
    simp only [sevenCentralActualPoint,pack,Fin.addCases_right]
    have hscale:Continuous sevenCentralScaleCoord:=continuous_apply (Fin.natAdd 36 (0:Fin 1))
    exact ((continuous_pi_iff.mp (sevenCentralOmegaTarget_continuous r c Ω b)) j).comp hscale

theorem sevenCentralActualPoint_mem (d:SevenConeBoxData) (r c Ω s0 s1:ℝ) (b:Fin 45 → ℝ)
    (hwnd:∀ s∈Icc s0 s1,∀ j:Fin 38,
      d.p j-d.e j ≤ sevenCentralOmegaTarget r c Ω b s j ∧
      sevenCentralOmegaTarget r c Ω b s j ≤ d.p j+d.e j)
    (w:SevenCentralJoin) (hw:w∈RealBox (sevenCentralLo d.r s0) (sevenCentralHi d.r s1)):
    sevenCentralActualPoint r c Ω b w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d):=by
  have hs:sevenCentralScaleCoord w∈Icc s0 s1:=by
    constructor
    · have h:=hw.1 (Fin.natAdd 36 (0:Fin 1))
      simpa only [sevenCentralLo,pack,Fin.addCases_right,sevenCentralScaleCoord,rightPart] using h
    · have h:=hw.2 (Fin.natAdd 36 (0:Fin 1))
      simpa only [sevenCentralHi,pack,Fin.addCases_right,sevenCentralScaleCoord,rightPart] using h
  constructor
  · intro i
    refine @Fin.addCases 36 38
      (fun i=>sevenConeBoxLo d i ≤ sevenCentralActualPoint r c Ω b w i) ?_ ?_ i
    · intro j
      simp only [sevenConeBoxLo,sevenCentralActualPoint,pack,Fin.addCases_left,leftPart]
      simpa only [sevenCentralLo,pack,Fin.addCases_left] using hw.1 (Fin.castAdd 1 j)
    · intro j
      simp only [sevenConeBoxLo,sevenCentralActualPoint,pack,Fin.addCases_right]
      exact (hwnd _ hs j).1
  · intro i
    refine @Fin.addCases 36 38
      (fun i=>sevenCentralActualPoint r c Ω b w i ≤ sevenConeBoxHi d i) ?_ ?_ i
    · intro j
      simp only [sevenConeBoxHi,sevenCentralActualPoint,pack,Fin.addCases_left,leftPart]
      simpa only [sevenCentralHi,pack,Fin.addCases_left] using hw.2 (Fin.castAdd 1 j)
    · intro j
      simp only [sevenConeBoxHi,sevenCentralActualPoint,pack,Fin.addCases_right]
      exact (hwnd _ hs j).2

#print axioms sevenCentralRawRoot_continuous
#print axioms sevenCentralActualPoint_mem
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointCellEq.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 40000
set_option maxRecDepth 256
attribute [local irreducible] originalPrefixBad37 originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta physicalSampleRadius physicalSampleShift physicalSampleDirection sevenTGrid sevenKGrid samplePrefixBad samplePrefixMap sampleHighT sampleHighK sampleHighGamma sampleHighDelta

theorem physicalSampleCellGood_eq (a:Fin 37) (b:Bool) (n k:ℕ) :
    {p:SevenPhysicalSample | p.2∈originalPhysicalCellGood (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p) n k} =
    (sampleHighT a ⁻¹' Ioc (sevenTGrid n) (sevenTGrid (n+1))) ∩
    ((sampleHighK a b ⁻¹' Ioc (sevenKGrid k) (sevenKGrid (k+1))) ∩ (samplePrefixBad a b n k)ᶜ) := by
  apply Set.ext
  intro p
  rw [Set.mem_ofPred_eq, originalPhysicalCellGood_mem, Set.mem_inter_iff, Set.mem_inter_iff, Set.mem_preimage, Set.mem_preimage, Set.mem_compl_iff, samplePrefixBad_mem, sampleHighT_read, sampleHighK_read, sampleHighGamma_read, sampleHighDelta_read]

#print axioms physicalSampleCellGood_eq
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalChartInverseCells.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 120000
attribute [local irreducible] originalHighT originalHighK originalHighGamma originalHighDelta sevenTKChart sevenTGrid sevenKGrid sevenSign

theorem originalHigh_inverse_cell_chart (R c:ℝ) (hR:0<R) (g d:Fin 2) (n k:ℕ) (t κ:ℝ)
    (ht:t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)))
    (hk:κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1))) :
    let u:=sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]
    originalHighT R u=t ∧ originalHighK R c u=κ ∧
      originalHighGamma R u=sevenSign g*t^2 ∧ originalHighDelta R c u=sevenSign d*t*κ := by
  have hn : 0≤sevenTGrid n := by unfold sevenTGrid; positivity
  have hk' : 0≤sevenKGrid k := by unfold sevenKGrid; positivity
  exact originalHigh_inverse_chart R c (sevenSign g) (sevenSign d) t κ hR
    (sevenSign_abs g) (sevenSign_abs d) (hn.trans_lt ht.1) (hk'.trans hk.1.le)

#print axioms originalHigh_inverse_cell_chart
end
end ChapterSixVolume
end

-- SevenConeMode0Margins.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000

def sevenMode0WidthQ (i : Fin 37) : ℚ :=
  (∑ j : Fin 36, |sevenMode0VQ i j| * sevenMode0rQ j) +
    ∑ j : Fin 38, |sevenMode0LQ i j| * sevenMode0eQ j

theorem sevenMode0Width_cast (i : Fin 37) :
    sevenConePointWidth sevenMode0Data i = (sevenMode0WidthQ i : ℝ) := by
  simp only [sevenConePointWidth,sevenMode0Data,sevenMode0WidthQ,
    Rat.cast_add,Rat.cast_sum,Rat.cast_mul,Rat.cast_abs]

theorem sevenMode0MarginQ :
    sevenMode0WidthQ 5 < sevenMode0CenterQ 5 ∧
    sevenMode0CenterQ 5 + sevenMode0WidthQ 5 < ((31/1000:ℚ)/(1123/100)) ∧
    sevenMode0WidthQ 21 < sevenMode0CenterQ 21 := by
  decide +kernel

theorem sevenMode0_affine_margin :
    sevenConePointWidth sevenMode0Data 5<sevenMode0Data.x0 5 ∧
    sevenMode0Data.x0 5+sevenConePointWidth sevenMode0Data 5<sevenConeEta/sevenConeC ∧
    sevenConePointWidth sevenMode0Data 21<sevenMode0Data.x0 21 := by
  rw [sevenMode0Width_cast,sevenMode0Width_cast]
  have h:=sevenMode0MarginQ
  constructor
  · change (sevenMode0WidthQ 5:ℝ)<(sevenMode0CenterQ 5:ℝ)
    exact_mod_cast h.1
  · constructor
    · change (sevenMode0CenterQ 5:ℝ)+(sevenMode0WidthQ 5:ℝ)<(31/1000:ℝ)/(1123/100)
      have hcast := (Rat.cast_lt (K:=ℝ)).2 h.2.1
      push_cast at hcast
      exact hcast
    · change (sevenMode0WidthQ 21:ℝ)<(sevenMode0CenterQ 21:ℝ)
      exact_mod_cast h.2.2

theorem sevenMode0_r_pos (i : Fin 36) : 0<sevenMode0Data.r i := by
  have h : ∀ j:Fin 36,0<sevenMode0rQ j := by decide +kernel
  change 0<(sevenMode0rQ i:ℝ)
  exact_mod_cast h i
theorem sevenMode0_e_pos (i : Fin 38) : 0<sevenMode0Data.e i := by
  have h : ∀ j:Fin 38,0<sevenMode0eQ j := by decide +kernel
  change 0<(sevenMode0eQ i:ℝ)
  exact_mod_cast h i

theorem sevenMode0_e_exact : sevenMode0Data.e=sevenConeExtRadius := by
  funext i
  fin_cases i <;> norm_num [sevenMode0Data,sevenMode0eQ,sevenMode0Edata,sevenConeExtRadius,
    sevenConeEta,sevenGraphActiveIndex,coneWeight]

#print axioms sevenMode0_affine_margin
#print axioms sevenMode0_r_pos
#print axioms sevenMode0_e_pos
#print axioms sevenMode0_e_exact
end
end ChapterSixVolume
end

-- SevenConeMode0InversePart00.lean
section
open scoped BigOperators
namespace ChapterSixVolume
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem sevenMode0InverseRow00 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 0 k*sevenMode0Cint k j)%1009 = if (0:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow00
theorem sevenMode0InverseRow01 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 1 k*sevenMode0Cint k j)%1009 = if (1:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow01
theorem sevenMode0InverseRow02 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 2 k*sevenMode0Cint k j)%1009 = if (2:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow02
theorem sevenMode0InverseRow03 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 3 k*sevenMode0Cint k j)%1009 = if (3:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow03
end ChapterSixVolume
end

-- SevenConeMode0InversePart01.lean
section
open scoped BigOperators
namespace ChapterSixVolume
set_option maxRecDepth 20000
set_option maxHeartbeats 4000000
theorem sevenMode0InverseRow04 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 4 k*sevenMode0Cint k j)%1009 = if (4:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow04
theorem sevenMode0InverseRow05 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 5 k*sevenMode0Cint k j)%1009 = if (5:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow05
theorem sevenMode0InverseRow06 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 6 k*sevenMode0Cint k j)%1009 = if (6:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow06
theorem sevenMode0InverseRow07 : ∀ j : Fin 36, (∑ k, sevenMode0Bint 7 k*sevenMode0Cint k j)%1009 = if (7:Fin 36)=j then 1 else 0 := by
  decide +kernel
#print axioms sevenMode0InverseRow07
end ChapterSixVolume
end
