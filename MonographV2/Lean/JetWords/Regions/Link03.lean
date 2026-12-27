import SevenOriginalPrefixGoodOfNotBad
import JetWords.Regions.Link02
import SevenActualJointResidualIndicator
import JetWords.Regions.Identity12
import SixTauGraphContinuous
import SixNormalizedJoint

-- SevenOriginalCellHigh.lean
section
open Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 500000
attribute [local irreducible] originalPrefixBad37 actualFinPrefixGood

/-- Exact original chart cell high-coordinate guards, independently of
any residual graph/polynomial elaboration. -/
theorem originalCellGood_TK (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ) (u:Fin 2→ℝ)
    (h:u∈originalPhysicalCellGood R c z n k):
    0<originalHighT R u ∧ originalHighT R u≤(A:ℝ)*(n+1:ℕ)/B ∧
      (k:ℝ)/2880≤originalHighK R c u ∧ 0<originalHighK R c u:=by
  unfold originalPhysicalCellGood at h
  have ht0:0<originalHighT R u:=(show 0≤sevenTGrid n by unfold sevenTGrid;positivity).trans_lt h.1.1
  have he:sevenTGrid (n+1)=(A:ℝ)*(n+1:ℕ)/B:=by norm_num [sevenTGrid,A,B]; ring
  have ht:originalHighT R u≤(A:ℝ)*(n+1:ℕ)/B:=h.1.2.trans_eq he
  have hk:(k:ℝ)/2880≤originalHighK R c u:=h.2.1.1.le
  have hκ:0<originalHighK R c u:=(show 0≤sevenKGrid k by unfold sevenKGrid;positivity).trans_lt h.2.1.1
  exact ⟨ht0,ht,hk,hκ⟩

theorem originalCellGamma_abs (R:ℝ) (hR:0<R) (u:Fin 2→ℝ):
    |originalHighGamma R u|=(originalHighT R u)^2:=by
  unfold originalHighGamma originalHighT
  rw [abs_div,abs_of_nonneg (pow_nonneg hR.le _),
    Real.sq_sqrt (div_nonneg (abs_nonneg _) (pow_nonneg hR.le _))]

theorem originalCellDelta_abs (R c:ℝ) (hR:0<R) (u:Fin 2→ℝ) (ht:0<originalHighT R u):
    |originalHighDelta R c u|=originalHighT R u*originalHighK R c u:=by
  unfold originalHighDelta originalHighK
  rw [abs_div,abs_of_nonneg (pow_nonneg hR.le _)]
  field_simp [hR.ne',ht.ne']

theorem originalCellGood_prefix (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ) (u:Fin 2→ℝ)
    (h:u∈originalPhysicalCellGood R c z n k):
    (fun i:Fin 36=>z i.succ)∈actualFinPrefixGood (n+1) k (z 0/22)
      (originalHighGamma R u) (originalHighDelta R c u):=by
  unfold originalPhysicalCellGood at h
  exact originalPrefixGood_of_notBad37 (n+1) k (originalHighGamma R u) (originalHighDelta R c u) z h.2.2
#print axioms originalCellGood_TK
#print axioms originalCellGamma_abs
#print axioms originalCellDelta_abs
#print axioms originalCellGood_prefix
end
end ChapterSixVolume
end

-- SevenOriginalPhysicalGuards.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 350000
attribute [local irreducible] physicalAnchorRadius physicalAnchorDirection physicalAnchorShift actualAnchorPartitionSet actualPhysicalPrefixRows sevenOriginalPhysicalSplit sevenOriginalCoefficients

/-- For every actual maximizing region in the original 43 free coefficients,
all coefficient identities and weighted bounds for the true physical
seven-product reconstruction are consequences, not extra assumptions. -/
theorem originalPhysicalCoefficient_guards (a:Fin 37) (b:Bool) (y:Fin 43→ℝ)
    (hy:(sevenOriginalPhysicalSplit y).1.1∈actualAnchorPartitionSet (a,b)) :
    let low:=(sevenOriginalPhysicalSplit y).1.1
    let Y:=sevenOriginalCoefficients y
    let R:=physicalAnchorRadius a low
    let z:=physicalAnchorDirection a b low
    let c:=physicalAnchorShift a b low
    0<R ∧ |z 0|≤1 ∧ c=20*(Y 42/22) ∧ z 0=Y 42/R^2 ∧
    |Y 42|≤R^2 ∧ (∀ j∈slots, |Y j|≤R^(44-j)) ∧
    (∀ j∈slots, Y j/R^(44-j)=actualPhysicalPrefixRows (fun i:Fin 36=>z i.succ) j) := by
  let low:=(sevenOriginalPhysicalSplit y).1.1
  let Y:=sevenOriginalCoefficients y
  let R:=physicalAnchorRadius a low
  let z:=physicalAnchorDirection a b low
  let c:=physicalAnchorShift a b low
  change 0<R ∧ |z 0|≤1 ∧ c=20*(Y 42/22) ∧ z 0=Y 42/R^2 ∧
    |Y 42|≤R^2 ∧ (∀ j∈slots, |Y j|≤R^(44-j)) ∧
    (∀ j∈slots, Y j/R^(44-j)=actualPhysicalPrefixRows (fun i:Fin 36=>z i.succ) j)
  have hR : 0<R := physicalAnchorRadius_pos a b low hy
  have hu : ∀ i:Fin 37, |z i|≤1 := originalPhysicalDirection_unit a b low hy
  have hr0 : z 0=Y 42/R^2 := by
    have h := originalPhysicalDirection_read a b low hy 0
    change z 0=low 0/R^originalSevenWeight 0 at h
    rw [originalSevenWeight_zero] at h
    rw [show low 0=Y 42 from originalSplit_low_zero y] at h
    exact h
  have hc : c=20*(Y 42/22) := by
    unfold c physicalAnchorShift
    change 20*R^2*(z 0/22)=20*(Y 42/22)
    rw [hr0]
    field_simp [hR.ne']
  have habs (x:ℝ) (n:ℕ) (h:|x/R^n|≤1) : |x|≤R^n := by
    rw [abs_div,abs_of_pos (pow_pos hR _)] at h
    simpa only [one_mul] using (div_le_iff₀ (pow_pos hR n)).mp h
  have hs : ∀ j∈slots,∃ i:Fin 36, slots.idxOf j=i.val ∧ sevenSlotAt i.val=j := by
    intro j hj
    have hi:=List.idxOf_lt_length_of_mem hj
    have hi36:slots.idxOf j<36 := by simpa only [sevenSlots_length] using hi
    refine ⟨⟨slots.idxOf j,hi36⟩,rfl,?_⟩
    unfold sevenSlotAt
    rw [dite_eq_left hi,List.getElem_idxOf hi]
  have hread : ∀ j:ℕ,∀ i:Fin 36,sevenSlotAt i.val=j→z i.succ=Y j/R^(44-j) := by
    intro j i hj
    have h:=originalPhysicalDirection_read a b low hy i.succ
    change z i.succ=low i.succ/R^originalSevenWeight i.succ at h
    rw [originalSevenWeight_succ,show low i.succ=Y (sevenSlotAt i.val) from originalSplit_low_succ y i,hj] at h
    exact h
  refine ⟨hR,hu 0,hc,hr0,habs _ _ (hr0 ▸ hu 0),?_,?_⟩
  · intro j hj
    obtain ⟨i,_,hi⟩:=hs j hj
    exact habs _ _ (hread j i hi ▸ hu i.succ)
  · intro j hj
    obtain ⟨i,hi,hj'⟩:=hs j hj
    unfold actualPhysicalPrefixRows
    rw [dite_eq_left (hi.symm ▸ i.isLt)]
    have he : (⟨slots.idxOf j,hi.symm ▸ i.isLt⟩:Fin 36)=i := Fin.ext hi
    rw [he]
    exact (hread j i hj').symm

#print axioms originalPhysicalCoefficient_guards
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointHigh.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 400000
attribute [local irreducible] originalPrefixBad37 originalPhysicalFailureSet originalPhysicalCellGood sevenTKBad originalHighT originalHighK originalHighGamma originalHighDelta physicalAnchorRadius physicalAnchorShift physicalAnchorDirection actualAnchorPartitionSet sevenTGrid sevenKGrid

/-- Joint measurability of the original real high residual region in the
actual low/high product cube; the shift and radius are genuine functions
of the original low coordinates. -/
theorem physicalSampleHighBad_measurable (a:Fin 37) (b:Bool) :
    MeasurableSet {p:SevenPhysicalSample | p.2∈sevenTKBad (physicalSampleRadius a p) (physicalSampleShift a b p)} := by
  unfold sevenTKBad
  change MeasurableSet ({p:SevenPhysicalSample | p.2 0=0}ᶜ ∩
    ({p:SevenPhysicalSample | 2*|p.2 0|<(physicalSampleRadius a p)^3} ∩
     {p:SevenPhysicalSample | |p.2 1-physicalSampleShift a b p*p.2 0| <
       (1/10:ℝ)*Real.sqrt (|p.2 0| *(physicalSampleRadius a p)^7)}))
  have hr:=physicalSampleRadius_measurable a
  have hc:=physicalSampleShift_measurable a b
  have h0:=sampleHigh0_measurable
  have h1:=sampleHigh1_measurable
  have hm:=continuous_abs.measurable.comp h0
  have hs:=h1.sub (hc.mul h0)
  exact (measurableSet_eq_fun h0 measurable_const).compl.inter
    ((measurableSet_lt (hm.const_mul _) (hr.pow_const _)).inter
    (measurableSet_lt (continuous_abs.measurable.comp hs)
      ((Real.continuous_sqrt.measurable.comp (hm.mul (hr.pow_const _))).const_mul _)))


#print axioms physicalSampleHighBad_measurable

end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointInverse.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 150000
attribute [local irreducible] originalHighT originalHighK originalHighGamma originalHighDelta physicalSampleRadius physicalSampleShift physicalSampleDirection

def sampleHighT (a:Fin 37) (p:SevenPhysicalSample) : ℝ:=originalHighT (physicalSampleRadius a p) p.2
def sampleHighK (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) : ℝ:=originalHighK (physicalSampleRadius a p) (physicalSampleShift a b p) p.2
def sampleHighGamma (a:Fin 37) (p:SevenPhysicalSample) : ℝ:=originalHighGamma (physicalSampleRadius a p) p.2
def sampleHighDelta (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) : ℝ:=originalHighDelta (physicalSampleRadius a p) (physicalSampleShift a b p) p.2

private theorem sampleDelta_measurable (a:Fin 37) (b:Bool) : Measurable (fun p:SevenPhysicalSample=>p.2 1-physicalSampleShift a b p*p.2 0) :=
  sampleHigh1_measurable.sub ((physicalSampleShift_measurable a b).mul sampleHigh0_measurable)

theorem sampleHighT_measurable (a:Fin 37) : Measurable (sampleHighT a) := by
  unfold sampleHighT originalHighT
  exact Real.continuous_sqrt.measurable.comp ((continuous_abs.measurable.comp sampleHigh0_measurable).div ((physicalSampleRadius_measurable a).pow_const 3))

theorem sampleHighK_measurable (a:Fin 37) (b:Bool) : Measurable (sampleHighK a b) := by
  unfold sampleHighK originalHighK
  exact (continuous_abs.measurable.comp (sampleDelta_measurable a b)).div (((physicalSampleRadius_measurable a).pow_const 5).mul (sampleHighT_measurable a))

theorem sampleHighGamma_measurable (a:Fin 37) : Measurable (sampleHighGamma a) := by
  unfold sampleHighGamma originalHighGamma
  exact sampleHigh0_measurable.div ((physicalSampleRadius_measurable a).pow_const 3)

theorem sampleHighDelta_measurable (a:Fin 37) (b:Bool) : Measurable (sampleHighDelta a b) := by
  unfold sampleHighDelta originalHighDelta
  exact (sampleDelta_measurable a b).div ((physicalSampleRadius_measurable a).pow_const 5)

#print axioms sampleHighT_measurable
#print axioms sampleHighK_measurable
#print axioms sampleHighGamma_measurable
#print axioms sampleHighDelta_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureCellIndicator.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 100000
attribute [local irreducible] originalPrefixBad37 actualTKFamily originalPhysicalFailureFn originalPhysicalCellGood actualTKCellFamilyIndicator

theorem originalPhysicalFailureFn_le_cell_indicator (R c:ℝ) (z:Fin 37→ℝ)
    (u:Fin 2→ℝ) (i:Fin 24) (j:Fin 288) (sγ sΔ t κ:ℝ)
    (h : z∉actualTKFamily i.val j.val sγ sΔ (t,κ) →
      u∈originalPhysicalCellGood R c z i.val j.val) :
    originalPhysicalFailureFn R c z u ≤
      actualTKCellFamilyIndicator i.val j.val sγ sΔ ((t,κ),z) :=
  le_of_le_of_eq
    (originalPhysicalFailureFn_le_indicator R c z u i j
      (actualTKFamily i.val j.val sγ sΔ (t,κ)) h)
    (actualTKCellIndicator_eq i.val j.val sγ sΔ t κ z).symm

#print axioms originalPhysicalFailureFn_le_cell_indicator
end
end ChapterSixVolume
end

-- SevenPhysicalCellGenericMeasure.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 220000

/-- Abstract set-measure closure for the four physical coordinate maps.
No graph, cell index evaluator or original large prefix is unfolded. -/
theorem physical_good_measurable_generic (T K G D : (Fin 2→ℝ)→ℝ)
    (F : ℝ→ℝ→Set (Fin 37→ℝ)) (z : Fin 37→ℝ) (t0 t1 k0 k1 : ℝ)
    (hT : Measurable T) (hK : Measurable K) (hG : Measurable G) (hD : Measurable D)
    (hF : MeasurableSet {p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈F p.1.1 p.1.2}) :
    MeasurableSet {u | T u∈Ioc t0 t1 ∧ K u∈Ioc k0 k1 ∧ z∉F (G u) (D u)} := by
  let g : (Fin 2→ℝ)→(ℝ×ℝ)×(Fin 37→ℝ) := fun u=>((G u,D u),z)
  have hg : Measurable g := (hG.prodMk hD).prodMk measurable_const
  have h0 : MeasurableSet (T ⁻¹' Ioc t0 t1) := hT measurableSet_Ioc
  have h1 : MeasurableSet (K ⁻¹' Ioc k0 k1) := hK measurableSet_Ioc
  have hb : MeasurableSet (g ⁻¹' {p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈F p.1.1 p.1.2}) := hF.preimage hg
  change MeasurableSet ((T ⁻¹' Ioc t0 t1)∩((K ⁻¹' Ioc k0 k1)∩
    (g ⁻¹' {p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈F p.1.1 p.1.2})ᶜ))
  exact h0.inter (h1.inter hb.compl)

#print axioms physical_good_measurable_generic
end
end ChapterSixVolume
end

-- SevenConeJointInput.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Original box 0 affine matrix data. The first 36 variables are the
actual error z and the last 38 are the actual external theta. -/
structure SevenConeBoxData where
  x0 : Fin 37 → ℝ
  V0 : Matrix (Fin 37) (Fin 36) ℝ
  L0 : Matrix (Fin 37) (Fin 38) ℝ
  B0 : Matrix (Fin 36) (Fin 36) ℝ
  p : Fin 38 → ℝ
  e : Fin 38 → ℝ
  r : Fin 36 → ℝ

abbrev SevenConeJoin := Join (m:=36) (n:=38)

def sevenConeBoxLo (d : SevenConeBoxData) : SevenConeJoin :=
  pack (fun i => -d.r i) (fun j => d.p j-d.e j)
def sevenConeBoxHi (d : SevenConeBoxData) : SevenConeJoin :=
  pack d.r (fun j => d.p j+d.e j)

def sevenConePoint (d : SevenConeBoxData) (w : SevenConeJoin) (i : Fin 37) : ℝ :=
  d.x0 i + (∑ j : Fin 36, d.V0 i j * leftPart (m:=36) (n:=38) w j) +
    ∑ j : Fin 38, d.L0 i j * (rightPart (m:=36) (n:=38) w j-d.p j)

def sevenConeBoxInput (d : SevenConeBoxData) (w : SevenConeJoin) (i : ℕ) : ℝ :=
  if h : i<37 then sevenConePoint d w ⟨i,h⟩
  else if h' : i<75 then rightPart (m:=36) (n:=38) w ⟨i-37,by omega⟩ else 0

theorem sevenConeBoxInput_external (d : SevenConeBoxData) (w : SevenConeJoin) (j : Fin 38) :
    sevenConeBoxInput d w (j.val+37) = rightPart (m:=36) (n:=38) w j := by
  have h : ¬j.val+37<37 := by omega
  have h' : j.val+37<75 := by omega
  simp [sevenConeBoxInput,h,h']

theorem sevenAffinePoint_continuous {m n : ℕ} (c : ℝ) (a : Fin m→ℝ)
    (b p : Fin n→ℝ) :
    Continuous (fun w : Join (m:=m) (n:=n) =>
      c+(∑ j:Fin m,a j*leftPart (m:=m) (n:=n) w j)+
        ∑ j:Fin n,b j*(rightPart (m:=m) (n:=n) w j-p j)) := by
  have hL : Continuous (fun w : Join (m:=m) (n:=n) =>
      ∑ j:Fin m,a j*leftPart (m:=m) (n:=n) w j) := by
    apply continuous_finsetSum Finset.univ
    intro j _
    unfold leftPart
    exact continuous_const.mul (continuous_apply (Fin.castAdd n j))
  have hR : Continuous (fun w : Join (m:=m) (n:=n) =>
      ∑ j:Fin n,b j*(rightPart (m:=m) (n:=n) w j-p j)) := by
    apply continuous_finsetSum Finset.univ
    intro j _
    unfold rightPart
    exact continuous_const.mul ((continuous_apply (Fin.natAdd m j)).sub continuous_const)
  exact (continuous_const.add hL).add hR

theorem sevenConePoint_continuous (d : SevenConeBoxData) (i : Fin 37) :
    Continuous (fun w => sevenConePoint d w i) := by
  unfold sevenConePoint
  exact sevenAffinePoint_continuous (m:=36) (n:=38) (d.x0 i) (d.V0 i) (d.L0 i) d.p

theorem sevenConeBoxInput_continuous (d : SevenConeBoxData) (i : ℕ) :
    Continuous (fun w => sevenConeBoxInput d w i) := by
  by_cases h:i<37
  · simp only [sevenConeBoxInput,dite_eq_left h]
    exact sevenConePoint_continuous _ _
  · by_cases h':i<75
    · simp only [sevenConeBoxInput,dite_eq_right h,dite_eq_left h',rightPart]
      exact continuous_apply _
    · simp only [sevenConeBoxInput,dite_eq_right h,dite_eq_right h']
      exact continuous_const

/-- Exact required original external theta list in box 0:
36 active slot coefficients, then tau and rho. The scale xi/Omega
is the actual internal input x5, not a fixed external substitute. -/
def sevenConeRequired (c γ Ω : ℝ) (b : Fin 45 → ℝ) (ξ : ℝ) (j : Fin 38) : ℝ :=
  if h : j.val<36 then
    sevenNormSlots (ξ/Ω) 1 b ⟨sevenGraphActiveIndex ⟨j.val,h⟩,sevenGraphActiveIndex_lt ⟨j.val,h⟩⟩
  else if j.val=36 then sevenNormTau γ (ξ/Ω) 1
  else sevenNormRho c γ (ξ/Ω) 1

theorem sevenConeRequired_continuous (c γ Ω : ℝ) (b : Fin 45 → ℝ)
    (ξ : SevenConeJoin → ℝ) (hξ : Continuous ξ) :
    Continuous (fun w => sevenConeRequired c γ Ω b (ξ w)) := by
  apply continuous_pi
  intro j
  by_cases h : j.val<36
  · simp only [sevenConeRequired,dite_eq_left h]
    unfold sevenNormSlots
    split_ifs <;> fun_prop
  · by_cases h36 : j.val=36
    · simp only [sevenConeRequired,dite_eq_right h,ite_eq_left h36,sevenNormTau]
      fun_prop
    · simp only [sevenConeRequired,dite_eq_right h,ite_eq_right h36,sevenNormRho,sevenNormTau]
      fun_prop

def sevenConeBoxRoot (d : SevenConeBoxData) (w : SevenConeJoin) (i : Fin 36) : ℝ :=
  evalGraphReal sevenConeOps (sevenConeBoxInput d w) (sevenConeEnds[i.val]!)

theorem sevenConeBoxRoot_continuous (d : SevenConeBoxData) (i : Fin 36) :
    Continuous (fun w => sevenConeBoxRoot d w i) := by
  exact evalGraphReal_continuous sevenConeOps (sevenConeBoxInput d)
    (sevenConeBoxInput_continuous d) _

#print axioms sevenConeBoxInput_external
#print axioms sevenConeBoxInput_continuous
#print axioms sevenConeRequired_continuous
#print axioms sevenConeBoxRoot_continuous
end
end ChapterSixVolume
end
