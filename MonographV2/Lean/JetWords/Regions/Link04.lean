import JetWords.Regions.Link03
import SevenConeConstants
import SevenConeTopological
import SevenOriginalPrefixBad37Joint

-- SevenCertifiedGoodJointMap.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 80000
attribute [local irreducible] originalPrefixBad37 originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta physicalSampleRadius physicalSampleShift physicalSampleDirection sevenTGrid sevenKGrid

def samplePrefixMap (a:Fin 37) (b:Bool) (p:SevenPhysicalSample) : (ℝ×ℝ)×(Fin 37→ℝ) :=
    ((sampleHighGamma a p,sampleHighDelta a b p),physicalSampleDirection a b p)

theorem samplePrefixMap_measurable (a:Fin 37) (b:Bool) : Measurable (samplePrefixMap a b) :=
    ((sampleHighGamma_measurable a).prodMk (sampleHighDelta_measurable a b)).prodMk (physicalSampleDirection_measurable a b)


#print axioms samplePrefixMap_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalCellMeasurable.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 220000
attribute [local irreducible] originalPrefixBad37 originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta sevenTGrid sevenKGrid

theorem originalPhysicalCellGood_measurable (R c:ℝ) (z:Fin 37→ℝ) (n k:ℕ) :
    MeasurableSet (originalPhysicalCellGood R c z n k) := by
  unfold originalPhysicalCellGood
  exact physical_good_measurable_generic (originalHighT R) (originalHighK R c)
    (originalHighGamma R) (originalHighDelta R c) (originalPrefixBad37 (n+1) k) z
    (sevenTGrid n) (sevenTGrid (n+1)) (sevenKGrid k) (sevenKGrid (k+1))
    (originalHighT_measurable R) (originalHighK_measurable R c)
    (originalHighGamma_measurable R) (originalHighDelta_measurable R c)
    (originalPrefixBad37_joint_measurable (n+1) k)

#print axioms originalPhysicalCellGood_measurable
end
end ChapterSixVolume
end

-- SevenConeRequiredBound.lean
section
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 1000000

def sevenConeEta : ℝ := 31/1000
def sevenConeC : ℝ := 1123/100

/-- Exactly the 38 external box-0 radii from ADJOINT-CONE-44:
36 weighted slots, eta^3 for tau, eta^4 for rho. -/
def sevenConeExtRadius (j : Fin 38) : ℝ :=
  if h : j.val<36 then sevenConeEta^coneWeight (sevenGraphActiveIndex ⟨j.val,h⟩)
  else if j.val=36 then sevenConeEta^3 else sevenConeEta^4

theorem sevenNormSlots_one_abs (T : ℝ) (b : Fin 45→ℝ) (i : Fin 45) :
    |sevenNormSlots T 1 b i| = |b i| * |T|^coneWeight i.val := by
  unfold sevenNormSlots coneWeight
  split_ifs <;> simp [abs_mul,abs_pow]

/-- Physical external list inclusion under the original weighted cone
condition, expressed as powers instead of nth roots (no changed bound).
The scale may have either sign. -/
theorem sevenConeRequired_bound (c γ Ω ξ : ℝ) (b : Fin 45→ℝ)
    (hΩ : Ω≠0)
    (hξ : |ξ| ≤ sevenConeEta/sevenConeC)
    (hb : ∀ j : Fin 36,
       |b ⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩| ≤
         (sevenConeC * |Ω|)^coneWeight (sevenGraphActiveIndex j))
    (hγ : γ^2≤(sevenConeC * |Ω|)^3)
    (hcγ : |c*γ^2| ≤ (sevenConeC * |Ω|)^4)
    (j : Fin 38) :
    |sevenConeRequired c γ Ω b ξ j| ≤ sevenConeExtRadius j := by
  have hC : 0<sevenConeC := by norm_num [sevenConeC]
  have hΩ' : |Ω|≠0 := abs_ne_zero.mpr hΩ
  have ht : sevenConeC * |Ω| * |ξ/Ω| ≤ sevenConeEta := by
    calc
      _ = sevenConeC*(|ξ| / |Ω| * |Ω|) := by rw [abs_div]; ring
      _ = sevenConeC * |ξ| := by rw [div_mul_cancel₀ _ hΩ']
      _ ≤ sevenConeC*(sevenConeEta/sevenConeC) := mul_le_mul_of_nonneg_left hξ hC.le
      _ = sevenConeEta := by rw [mul_comm,div_mul_cancel₀ _ hC.ne']
  have ht0 : 0≤sevenConeC * |Ω| * |ξ/Ω| := by positivity
  have hp (w : ℕ) :
      (sevenConeC * |Ω|)^w * |ξ/Ω|^w ≤ sevenConeEta^w := by
    rw [←mul_pow]
    exact pow_le_pow_left₀ ht0 ht w
  by_cases hj : j.val<36
  · simp only [sevenConeRequired,sevenConeExtRadius,dite_eq_left hj,sevenNormSlots_one_abs]
    exact (mul_le_mul_of_nonneg_right (hb ⟨j.val,hj⟩) (pow_nonneg (abs_nonneg _) _)).trans (hp _)
  · by_cases h36 : j.val=36
    · simp only [sevenConeRequired,sevenConeExtRadius,dite_eq_right hj,ite_eq_left h36]
      rw [sevenNormTau,one_pow,div_one,abs_mul,abs_of_nonneg (sq_nonneg γ),abs_pow]
      exact (mul_le_mul_of_nonneg_right hγ (pow_nonneg (abs_nonneg _) _)).trans (hp 3)
    · simp only [sevenConeRequired,sevenConeExtRadius,dite_eq_right hj,ite_eq_right h36]
      rw [sevenNormRho,sevenNormTau,one_pow,div_one]
      have hform : -c*(γ^2*(ξ/Ω)^3)*(ξ/Ω)=-(c*γ^2)*(ξ/Ω)^4 := by ring
      rw [hform,abs_mul,abs_neg,abs_pow]
      exact (mul_le_mul_of_nonneg_right hcγ (pow_nonneg (abs_nonneg _) _)).trans (hp 4)

/-- Actual required-box condition for the exact source box center zero,
using its exact 38 radii and the checked upper xi bound. -/
theorem sevenConeBox_required_from_weight (d : SevenConeBoxData) (c γ Ω : ℝ) (b : Fin 45→ℝ)
    (hp : d.p=0) (he : d.e=sevenConeExtRadius)
    (hΩ : Ω≠0)
    (hξ : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      |sevenConeBoxInput d w 5| ≤ sevenConeEta/sevenConeC)
    (hb : ∀ j : Fin 36,
       |b ⟨sevenGraphActiveIndex j,sevenGraphActiveIndex_lt j⟩| ≤
         (sevenConeC * |Ω|)^coneWeight (sevenGraphActiveIndex j))
    (hγ : γ^2≤(sevenConeC * |Ω|)^3)
    (hcγ : |c*γ^2| ≤ (sevenConeC * |Ω|)^4) :
    ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d), ∀ j : Fin 38,
      d.p j-d.e j ≤ sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ∧
      sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ≤ d.p j+d.e j := by
  intro w hw j
  have h := abs_le.mp (sevenConeRequired_bound c γ Ω (sevenConeBoxInput d w 5) b hΩ (hξ w hw) hb hγ hcγ j)
  simpa only [hp,he,Pi.zero_apply,zero_sub,zero_add] using h

#print axioms sevenConeRequired_bound
#print axioms sevenConeBox_required_from_weight
end
end ChapterSixVolume
end

-- SevenConeCheckedJoint.lean
section
open Polynomial MultiplicationBudget Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 20000

theorem sevenConeBoxLo_lt_Hi (d : SevenConeBoxData)
    (hr : ∀ i,0<d.r i) (he : ∀ j,0<d.e j) :
    ∀ i,sevenConeBoxLo d i<sevenConeBoxHi d i := by
  intro i
  refine @Fin.addCases 36 38 (fun i=>sevenConeBoxLo d i<sevenConeBoxHi d i) ?_ ?_ i
  · intro j
    simp only [sevenConeBoxLo,sevenConeBoxHi,normalized_pack_left]
    linarith [hr j]
  · intro j
    simp only [sevenConeBoxLo,sevenConeBoxHi,normalized_pack_right]
    linarith [he j]

/-- Consume the exact original signed error row bounds and required external
box bounds, without falsely fixing theta independently of xi=x5. -/
theorem sevenConeCheckedJointRoot (d : SevenConeBoxData) (c γ Ω : ℝ) (b : Fin 45→ℝ)
    (hB : Function.Injective d.B0.mulVec)
    (hr : ∀ i,0<d.r i) (he : ∀ j,0<d.e j)
    (hrows : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d), ∀ i : Fin 36,
      |leftPart (m:=36) (n:=38) w i-(d.B0.mulVec (sevenConeBoxRoot d w)) i|<d.r i)
    (hext : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d), ∀ j : Fin 38,
      d.p j-d.e j ≤ sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ∧
      sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ≤ d.p j+d.e j) :
    ∃ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      sevenConeBoxRoot d w=0 ∧ rightPart (m:=36) (n:=38) w =
        sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) := by
  let req : SevenConeJoin → Fin 38 → ℝ :=
    fun w=>sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5)
  have hreq : Continuous req := sevenConeRequired_continuous c γ Ω b _
    (sevenConeBoxInput_continuous d 5)
  have hB' : Function.Injective d.B0.mulVecLin := by
    intro x y h
    apply hB
    simpa only [Matrix.mulVecLin_apply] using h
  have hcont : Continuous (jointStep d.B0.mulVecLin (sevenConeBoxRoot d) req) := by
    apply continuous_pi
    intro i
    refine @Fin.addCases 36 38
      (fun i=>Continuous (fun w=>jointStep d.B0.mulVecLin (sevenConeBoxRoot d) req w i)) ?_ ?_ i
    · intro j
      simp only [jointStep,normalized_pack_left,Pi.sub_apply,Matrix.mulVecLin_apply,leftPart]
      change Continuous (fun w:SevenConeJoin=>w (Fin.castAdd 38 j)-
        ∑ k:Fin 36,d.B0 j k*sevenConeBoxRoot d w k)
      exact (continuous_apply _).sub (continuous_finsetSum Finset.univ
        (f:=fun k w=>d.B0 j k*sevenConeBoxRoot d w k)
        fun k _=>continuous_const.mul (sevenConeBoxRoot_continuous d k))
    · intro j
      simp only [jointStep,normalized_pack_right]
      change Continuous (fun w:SevenConeJoin=>req w j)
      exact (continuous_pi_iff.mp hreq) j
  have hmap : MapsTo (jointStep d.B0.mulVecLin (sevenConeBoxRoot d) req)
      (RealBox (sevenConeBoxLo d) (sevenConeBoxHi d))
      (RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)) := by
    intro w hw
    constructor
    · intro i
      refine @Fin.addCases 36 38 (fun i=>sevenConeBoxLo d i ≤
        jointStep d.B0.mulVecLin (sevenConeBoxRoot d) req w i) ?_ ?_ i
      · intro j
        simp only [sevenConeBoxLo,jointStep,normalized_pack_left,Pi.sub_apply,Matrix.mulVecLin_apply]
        exact (abs_lt.mp (hrows w hw j)).1.le
      · intro j
        simp only [sevenConeBoxLo,jointStep,normalized_pack_right]
        exact (hext w hw j).1
    · intro i
      refine @Fin.addCases 36 38 (fun i=>jointStep d.B0.mulVecLin (sevenConeBoxRoot d) req w i ≤
        sevenConeBoxHi d i) ?_ ?_ i
      · intro j
        simp only [sevenConeBoxHi,jointStep,normalized_pack_left,Pi.sub_apply,Matrix.mulVecLin_apply]
        exact (abs_lt.mp (hrows w hw j)).2.le
      · intro j
        simp only [sevenConeBoxHi,jointStep,normalized_pack_right]
        exact (hext w hw j).2
  exact joint_residual_exists (sevenConeBoxLo_lt_Hi d hr he) d.B0.mulVecLin hB'
    (sevenConeBoxRoot d) req hcont hmap

/-- The exact box 0 certificate consumer. All quantitative hypotheses
are the original checked inequalities, with no replacement physical target.
The certificate proof must still discharge these hypotheses for the
original numerical matrices and all admissible b. -/
theorem sevenConeCheckedJointComputes (d : SevenConeBoxData) (c γ Ω : ℝ) (b : Fin 45→ℝ)
    (hΩ : Ω≠0)
    (htop : b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hB : Function.Injective d.B0.mulVec)
    (hr : ∀ i,0<d.r i) (he : ∀ j,0<d.e j)
    (hrows : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d), ∀ i : Fin 36,
      |leftPart (m:=36) (n:=38) w i-(d.B0.mulVec (sevenConeBoxRoot d w)) i|<d.r i)
    (hext : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d), ∀ j : Fin 38,
      d.p j-d.e j ≤ sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ∧
      sevenConeRequired c γ Ω b (sevenConeBoxInput d w 5) j ≤ d.p j+d.e j)
    (hξ : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),0<sevenConeBoxInput d w 5)
    (hguard : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      evalGraphReal sevenConeOps (sevenConeBoxInput d w) (sevenConeEnds[36]!)≠0)
    (hkap : ∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      0<evalGraphReal sevenConeOps (sevenConeBoxInput d w) 21) :
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b) := by
  obtain ⟨w,hw,hzero,hθ⟩:=sevenConeCheckedJointRoot d c γ Ω b hB hr he hrows hext
  let x := sevenConeBoxInput d w
  let v := evalGraphReal sevenConeOps x
  apply sevenConeGraphComputes c γ Ω (x 5) x v b
    (evalGraphReal_realizes _ _ sevenConeGraphTopological) hΩ (hξ w hw).ne' rfl htop
  · have h := sevenConeBoxInput_external d w (36:Fin 38)
    change x 73=rightPart (m:=36) (n:=38) w (36:Fin 38) at h
    rw [h,congrFun hθ (36:Fin 38)]
    norm_num [sevenConeRequired,x]
  · have h := sevenConeBoxInput_external d w (37:Fin 38)
    change x 74=rightPart (m:=36) (n:=38) w (37:Fin 38) at h
    rw [h,congrFun hθ (37:Fin 38)]
    norm_num [sevenConeRequired,x]
  · intro j
    let j' : Fin 38 := ⟨j.val,by omega⟩
    have h := sevenConeBoxInput_external d w j'
    change x (j.val+37)=rightPart (m:=36) (n:=38) w j' at h
    rw [h,congrFun hθ j']
    simp [sevenConeRequired,j',j.isLt,x]
  · exact hguard w hw
  · exact hkap w hw
  · intro j
    exact congrFun hzero j

#print axioms sevenConeGraphTopological
#print axioms sevenConeCheckedJointRoot
#print axioms sevenConeCheckedJointComputes
end
end ChapterSixVolume
end

-- SevenConeNormalizedInput.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 12000
set_option maxHeartbeats 4000000

/-- Unit-coordinate normalization of the actual original 36+38 box.
The error coordinates precede external coordinates, as in the original
dyadic verifier, with no change of graph input ordering. -/
def sevenConeNormalizedPoint (d:SevenConeBoxData) (v:SevenConeJoin):SevenConeJoin :=
  pack (fun j=>d.r j*leftPart (m:=36) (n:=38) v j)
    (fun j=>d.p j+d.e j*rightPart (m:=36) (n:=38) v j)

theorem sevenConeBox_normalize_exists (d:SevenConeBoxData)
    (hr:∀ i,0<d.r i) (he:∀ j,0<d.e j)
    (w:SevenConeJoin) (hw:w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)):
    ∃ v:SevenConeJoin,(∀ j,|v j|≤1)∧sevenConeNormalizedPoint d v=w:=by
  let v:SevenConeJoin:=pack (fun j=>leftPart (m:=36) (n:=38) w j/d.r j)
    (fun j=>(rightPart (m:=36) (n:=38) w j-d.p j)/d.e j)
  refine ⟨v,?_,?_⟩
  · intro i
    refine @Fin.addCases 36 38 (fun i=>|v i|≤1) ?_ ?_ i
    · intro j
      simp only [v,normalized_pack_left,abs_div,abs_of_pos (hr j),div_le_iff₀ (hr j),one_mul]
      apply abs_le.mpr
      exact ⟨by simpa only [sevenConeBoxLo,normalized_pack_left,leftPart] using hw.1 (Fin.castAdd 38 j),
        by simpa only [sevenConeBoxHi,normalized_pack_left,leftPart] using hw.2 (Fin.castAdd 38 j)⟩
    · intro j
      simp only [v,normalized_pack_right,abs_div,abs_of_pos (he j),div_le_iff₀ (he j),one_mul]
      have hl:=hw.1 (Fin.natAdd 36 j)
      have hu:=hw.2 (Fin.natAdd 36 j)
      simp only [sevenConeBoxLo,sevenConeBoxHi,normalized_pack_right] at hl hu
      change d.p j-d.e j≤rightPart (m:=36) (n:=38) w j at hl
      change rightPart (m:=36) (n:=38) w j≤d.p j+d.e j at hu
      apply abs_le.mpr
      constructor <;> linarith
  · funext i
    refine @Fin.addCases 36 38 (fun i=>sevenConeNormalizedPoint d v i=w i) ?_ ?_ i
    · intro j
      simp only [sevenConeNormalizedPoint,normalized_pack_left,leftPart,v]
      field_simp [(hr j).ne']
    · intro j
      simp only [sevenConeNormalizedPoint,normalized_pack_right,rightPart,v]
      field_simp [(he j).ne']
      ring

def sevenConeNormalizedCenter (d:SevenConeBoxData) (i:ℕ):ℝ :=
  if h:i<37 then d.x0 ⟨i,h⟩ else if h':i<75 then d.p ⟨i-37,by omega⟩ else 0

def sevenConeNormalizedRow (d:SevenConeBoxData) (i:ℕ):SevenConeJoin :=
  if h:i<37 then
    pack (fun j=>d.V0 ⟨i,h⟩ j*d.r j) (fun j=>d.L0 ⟨i,h⟩ j*d.e j)
  else if _h':i<75 then
    pack (fun _=>0) (fun j=>if j.val=i-37 then d.e j else 0)
  else 0

/-- The exact input center/affine row used by verify_seven_dyadic.py
in mode 0, with F = identity and p = zero in that original box. -/
theorem sevenConeNormalizedInput_eq (d:SevenConeBoxData) (v:SevenConeJoin) (i:ℕ):
    sevenConeBoxInput d (sevenConeNormalizedPoint d v) i =
      sevenConeNormalizedCenter d i + ∑ j:Fin 74,sevenConeNormalizedRow d i j*v j:=by
  by_cases hi:i<37
  · simp only [sevenConeBoxInput,sevenConeNormalizedRow,sevenConeNormalizedCenter,dite_eq_left hi,sevenConePoint]
    change _ = _ + ∑ j:Fin (36+38), _
    rw [Fin.sum_univ_add]
    simp only [sevenConeNormalizedPoint,left_pack,right_pack,normalized_pack_left,normalized_pack_right,add_sub_cancel_left]
    simp only [leftPart,rightPart,mul_assoc,add_assoc]
  · by_cases h':i<75
    · let k:Fin 38:=⟨i-37,by omega⟩
      simp only [sevenConeBoxInput,sevenConeNormalizedRow,sevenConeNormalizedCenter,dite_eq_right hi,dite_eq_left h']
      change _ = _ + ∑ j:Fin (36+38), _
      rw [Fin.sum_univ_add]
      simp only [sevenConeNormalizedPoint,right_pack,normalized_pack_left,normalized_pack_right,zero_mul,Finset.sum_const_zero,zero_add]
      have hsum :
          (∑ j:Fin 38,(if j.val=i-37 then d.e j else 0)*v (Fin.natAdd 36 j))=
            d.e k*v (Fin.natAdd 36 k):=by
        rw [Finset.sum_eq_single k]
        · simp [k]
        · intro j _ hj
          have hn:j.val≠i-37:=by
            intro heq
            apply hj
            exact Fin.ext heq
          simp [hn]
        · simp
      rw [hsum]
      rfl
    · simp [sevenConeBoxInput,sevenConeNormalizedRow,sevenConeNormalizedCenter,hi,h']

#print axioms sevenConeBox_normalize_exists
#print axioms sevenConeNormalizedInput_eq
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointBad.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 30000
set_option maxRecDepth 256
attribute [local irreducible] originalPrefixBad37 samplePrefixMap

def samplePrefixBad (a:Fin 37) (b:Bool) (n k:ℕ) : Set SevenPhysicalSample :=
  (samplePrefixMap a b) ⁻¹' {p:(ℝ×ℝ)×(Fin 37→ℝ) | p.2∈originalPrefixBad37 (n+1) k p.1.1 p.1.2}

theorem samplePrefixBad_measurable (a:Fin 37) (b:Bool) (n k:ℕ) : MeasurableSet (samplePrefixBad a b n k) := by
  unfold samplePrefixBad
  exact (originalPrefixBad37_joint_measurable (n+1) k).preimage (samplePrefixMap_measurable a b)

#print axioms samplePrefixBad_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalFailureSet.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 700000
attribute [local irreducible] originalPhysicalCellGood originalPhysicalFailureSet originalPhysicalFailureFn sevenTKBad
theorem originalPhysicalFailureFn_measurable (R c:ℝ) (z:Fin 37→ℝ) :
    Measurable (originalPhysicalFailureFn R c z) := by
  unfold originalPhysicalFailureFn
  apply measurable_const.indicator
  unfold originalPhysicalFailureSet
  exact (sevenTKBad_measurable R c).diff (MeasurableSet.iUnion (fun n:Fin 24=>
    MeasurableSet.iUnion (fun k:Fin 288=>originalPhysicalCellGood_measurable R c z n.val k.val)))


#print axioms originalPhysicalFailureFn_measurable
end
end ChapterSixVolume
end
