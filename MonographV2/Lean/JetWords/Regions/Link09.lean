import JetWords.Regions.Link06
import JetWords.Regions.Link04
import MaskedPrefixRun
import JetWords.Regions.Link07
import SevenWindowCorners
import SevenConeTopological
import SevenActualTKFamilyMembership
import JetWords.Regions.Link02
import JetWords.Regions.Link05

-- SevenConeMode0MaskedInput.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 15000

def sevenMode0NormCenterQ (i:ℕ):ℚ:=
  if h:i<37 then sevenMode0CenterQ ⟨i,h⟩ else 0

def sevenMode0NormRowQ (i:ℕ) (j:Fin 74):ℚ:=
  if h:i<37 then
    Fin.addCases (fun a=>sevenMode0VQ ⟨i,h⟩ a*sevenMode0rQ a)
      (fun a=>sevenMode0LQ ⟨i,h⟩ a*sevenMode0eQ a) j
  else Fin.addCases (fun _=>0)
    (fun a=>if a.val=i-37 ∧ i<75 then sevenMode0eQ a else 0) j

theorem sevenMode0NormCenter_cast (i:ℕ):
    (sevenMode0NormCenterQ i:ℝ)=sevenConeNormalizedCenter sevenMode0Data i:=by
  by_cases h:i<37
  · simp [sevenMode0NormCenterQ,sevenConeNormalizedCenter,sevenMode0Data,h]
  · by_cases h':i<75 <;>
      simp [sevenMode0NormCenterQ,sevenConeNormalizedCenter,sevenMode0Data,h,h']

theorem sevenMode0NormRow_cast (i:ℕ) (j:Fin 74):
    (sevenMode0NormRowQ i j:ℝ)=sevenConeNormalizedRow sevenMode0Data i j:=by
  refine @Fin.addCases 36 38 (fun j=>(sevenMode0NormRowQ i j:ℝ)=
    sevenConeNormalizedRow sevenMode0Data i j) ?_ ?_ j
  · intro a
    by_cases h:i<37
    · simp [sevenMode0NormRowQ,sevenConeNormalizedRow,sevenMode0Data,h,
        normalized_pack_left,Rat.cast_mul]
    · by_cases h':i<75 <;>
        simp [sevenMode0NormRowQ,sevenConeNormalizedRow,sevenMode0Data,h,h',normalized_pack_left]
  · intro a
    by_cases h:i<37
    · simp [sevenMode0NormRowQ,sevenConeNormalizedRow,sevenMode0Data,h,
        normalized_pack_right,Rat.cast_mul]
    · by_cases h':i<75
      · by_cases ha:a.val=i-37 <;>
          simp [sevenMode0NormRowQ,sevenConeNormalizedRow,sevenMode0Data,h,h',ha,
            normalized_pack_right]
      · simp [sevenMode0NormRowQ,sevenConeNormalizedRow,h,h']

def sevenRationalIvl (S:ℤ) (q:ℚ):DyadicIvl:=
  DyadicIvl.ofFrac S q.num q.den

theorem sevenRationalIvl_holds (S:ℤ) (q:ℚ):
    (sevenRationalIvl S q).Holds S (q:ℝ):=by
  unfold sevenRationalIvl
  rw [Rat.cast_def]
  simpa only [Int.cast_natCast] using
    (DyadicIvl.ofFrac_holds (S:=S) (a:=q.num) (b:=(q.den:ℤ))
      (by exact_mod_cast q.den_pos))

def sevenMode0InputJet (S:ℤ) (K i:ℕ):DyadicJet (Fin 74) (Fin K):=
  ⟨sevenRationalIvl S (sevenMode0NormCenterQ i),
    fun j=>sevenRationalIvl S (sevenMode0NormRowQ i j),
    fun _ _=>⟨0,0⟩,fun _=>⟨0,0⟩⟩

def sevenMode0InputModel (K i:ℕ):TaylorModel (Fin 74) (Fin K):=
  ⟨sevenConeNormalizedCenter sevenMode0Data i,
   sevenConeNormalizedRow sevenMode0Data i,fun _ _=>0,fun _=>0⟩

theorem sevenMode0Input_sound (S:ℤ) (K i:ℕ):
    (sevenMode0InputJet S K i).Sound S (sevenMode0InputModel K i):=by
  refine ⟨?_,?_,?_,?_⟩
  · change (sevenRationalIvl S (sevenMode0NormCenterQ i)).Holds S
      (sevenConeNormalizedCenter sevenMode0Data i)
    rw [←sevenMode0NormCenter_cast i]
    exact sevenRationalIvl_holds S _
  · intro j
    change (sevenRationalIvl S (sevenMode0NormRowQ i j)).Holds S
      (sevenConeNormalizedRow sevenMode0Data i j)
    rw [←sevenMode0NormRow_cast i j]
    exact sevenRationalIvl_holds S _
  · intro j k
    simp [sevenMode0InputJet,sevenMode0InputModel,DyadicIvl.Holds]
  · intro f
    simp [sevenMode0InputJet,sevenMode0InputModel,DyadicIvl.Holds]

theorem sevenMode0Input_eval (K i:ℕ) (v:Fin 74→ℝ) (u:Fin K→ℝ):
    (sevenMode0InputModel K i).eval v u =
      sevenConeBoxInput sevenMode0Data (sevenConeNormalizedPoint sevenMode0Data v) i:=by
  rw [sevenConeNormalizedInput_eq]
  simp [sevenMode0InputModel,TaylorModel.eval,TaylorModel.linear,TaylorModel.quadratic,TaylorModel.tails]

#print axioms sevenMode0NormRow_cast
#print axioms sevenMode0Input_sound
#print axioms sevenMode0Input_eval
end
end ChapterSixVolume
end

-- SevenCentralGuardAffine.lean
section
open Set
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 2000000

/-- Exact actual central guard, retaining the independently varying a=x5
and the literal second physical external coordinate xi=x38. -/
theorem sevenCubeGuard_formula (x v:ℕ→ℝ) (hg:GraphRealizes sevenCubeOps x v):
    v (sevenCubeEnds[36]!)=(7/9:ℝ)*x 0*(11*x 4-2*x 5)+x 38/4:=by
  rw [sevenCubeGuardActual x v hg]
  norm_num [g7,sevenW,sevenD,sevenE]
  ring

theorem sevenCentralF_top_apply (r:ℝ) (u:Fin 38→ℝ) (i:Fin 2):
    (sevenCentralF r).mulVec u (Fin.castAdd 36 i)=u (Fin.castAdd 36 i):=by
  unfold Matrix.mulVec dotProduct
  simp [sevenCentralF]

/-- Actual guard lower bound, valid even for the two original boxes in
which both factors are negative and for the wrong-sign intermediate a. -/
def sevenCentralGuardLower (d:SevenConeBoxData):ℝ:=
  let alo:=d.x0 0-sevenConePointWidth d 0
  let ahi:=d.x0 0+sevenConePointWidth d 0
  let blo:=11*(d.x0 4-sevenConePointWidth d 4)-2*(d.x0 5+sevenConePointWidth d 5)
  let bhi:=11*(d.x0 4+sevenConePointWidth d 4)-2*(d.x0 5-sevenConePointWidth d 5)
  (7/9:ℝ)*min (min (alo*blo) (alo*bhi)) (min (ahi*blo) (ahi*bhi))+
    (d.p 1-d.e 1)/4

theorem sevenCentralGuard_affine (d:SevenConeBoxData) (r:ℝ) (hTopo:GraphTopological sevenCubeOps)
    (hguard:0<sevenCentralGuardLower d) (w:SevenConeJoin)
    (hw:w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d)):
    0<evalGraphReal sevenCubeOps (sevenCentralRawInput d r w) (sevenCubeEnds[36]!):=by
  let x:=sevenCentralRawInput d r w
  have hg:GraphRealizes sevenCubeOps x (evalGraphReal sevenCubeOps x):=
    evalGraphReal_realizes _ _ hTopo
  have ha:=abs_le.mp (sevenConePoint_width d w hw (0:Fin 37))
  have h4:=abs_le.mp (sevenConePoint_width d w hw (4:Fin 37))
  have h5:=abs_le.mp (sevenConePoint_width d w hw (5:Fin 37))
  have hx0:x 0=sevenConePoint d w 0:=rfl
  have hx4:x 4=sevenConePoint d w 4:=rfl
  have hx5:x 5=sevenConePoint d w 5:=rfl
  have hA:x 0∈Icc (d.x0 0-sevenConePointWidth d 0)
      (d.x0 0+sevenConePointWidth d 0):=by
    constructor <;> rw [hx0] <;> linarith [ha.1,ha.2]
  have hB:11*x 4-2*x 5∈Icc
      (11*(d.x0 4-sevenConePointWidth d 4)-2*(d.x0 5+sevenConePointWidth d 5))
      (11*(d.x0 4+sevenConePointWidth d 4)-2*(d.x0 5-sevenConePointWidth d 5)):=by
    constructor <;> rw [hx4,hx5] <;> linarith [h4.1,h4.2,h5.1,h5.2]
  have hprod:=
    (corner_product_bounds hA hB).1
  have hxi:x 38=rightPart (m:=36) (n:=38) w 1:=by
    have h:=sevenCentralRawInput_external d r w (1:Fin 38)
    change x 38=(sevenCentralF r).mulVec (rightPart (m:=36) (n:=38) w) (Fin.castAdd 36 (1:Fin 2)) at h
    rw [h,sevenCentralF_top_apply]
    apply congrArg (rightPart (m:=36) (n:=38) w)
    exact Fin.ext (by rfl)
  have hlo:d.p 1-d.e 1≤x 38:=by
    rw [hxi]
    simpa only [sevenConeBoxLo,normalized_pack_right,rightPart] using hw.1 (Fin.natAdd 36 (1:Fin 38))
  change 0<evalGraphReal sevenCubeOps x (sevenCubeEnds[36]!)
  rw [sevenCubeGuard_formula x _ hg]
  unfold sevenCentralGuardLower at hguard
  dsimp only at hguard
  linarith

theorem sevenCentralRatCast_min (a b:ℚ):
    ((min a b:ℚ):ℝ)=min (a:ℝ) (b:ℝ):=by
  by_cases h:a≤b
  · rw [min_eq_left h,min_eq_left (by exact_mod_cast h : (a:ℝ)≤(b:ℝ))]
  · have hh:b≤a:=le_of_not_ge h
    rw [min_eq_right hh,min_eq_right (by exact_mod_cast hh : (b:ℝ)≤(a:ℝ))]

#print axioms sevenCentralGuard_affine
end
end ChapterSixVolume
end

-- SevenCentralPhysicalConsumer.lean
section
open Set Polynomial MultiplicationBudget
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- The actual central-rectangle endpoint: after the original signed
numeric independent box rows, external window and endpoint margin
checks, the genuine seven-product output follows. The independent
scale interval is not an arbitrary assumed solution. -/
theorem sevenCentralComputes_from_checked_box
    (d:SevenConeBoxData) (r c γ Ω s0 s1:ℝ) (b:Fin 45 → ℝ)
    (hTopo:GraphTopological sevenCubeOps)
    (hs0:0<s0) (hs:s0<s1) (hγ:γ^2=1)
    (htop:b 44=1 ∧ b 43=0 ∧ b 42=0 ∧ b 41=1 ∧ b 39=Ω)
    (hr:∀ i,0<d.r i) (hB:Function.Injective d.B0.mulVec)
    (hwnd:∀ s∈Icc s0 s1,∀ j:Fin 38,
      d.p j-d.e j ≤ sevenCentralOmegaTarget r c Ω b s j ∧
      sevenCentralOmegaTarget r c Ω b s j ≤ d.p j+d.e j)
    (hrows:∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),∀ i:Fin 36,
      |leftPart (m:=36) (n:=38) w i-(d.B0.mulVec (sevenCentralRawRoot d r w)) i|<d.r i)
    (hguard:∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),
      evalGraphReal sevenCubeOps (sevenCentralRawInput d r w) (sevenCubeEnds[36]!)≠0)
    (hkap:∀ w∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d),0<sevenCentralRawInput d r w 21)
    (hlo:∀ w∈RealBox (sevenCentralLo d.r s0) (sevenCentralHi d.r s1),
      sevenCentralScaleCoord w=s0 → 
      s0^3<sevenCentralRawInput d r (sevenCentralActualPoint r c Ω b w) 5)
    (hhi:∀ w∈RealBox (sevenCentralLo d.r s0) (sevenCentralHi d.r s1),
      sevenCentralScaleCoord w=s1 → 
      sevenCentralRawInput d r (sevenCentralActualPoint r c Ω b w) 5<s1^3):
    Computes (inputs ℝ) 7 (decodeSlots ((X:P)^2+C c) (C γ*X) b):=by
  let f:=sevenCentralRawRoot d r ∘ sevenCentralActualPoint r c Ω b
  let a:=fun w=>sevenCentralRawInput d r (sevenCentralActualPoint r c Ω b w) 5
  have hf:Continuous f:=(sevenCentralRawRoot_continuous d r).comp
    (sevenCentralActualPoint_continuous r c Ω b)
  have ha:Continuous a:=(sevenCentralRawInput_continuous d r 5).comp
    (sevenCentralActualPoint_continuous r c Ω b)
  have hrows':∀ w∈RealBox (sevenCentralLo d.r s0) (sevenCentralHi d.r s1),
      ∀ i:Fin 36,|leftPart (m:=36) (n:=1) w i-(d.B0.mulVec (f w)) i|<d.r i:=by
    intro w hw i
    have hmem:=sevenCentralActualPoint_mem d r c Ω s0 s1 b hwnd w hw
    have hh:=hrows _ hmem i
    simpa only [sevenCentralActualPoint,left_pack,f,Function.comp_apply] using hh
  obtain ⟨w,hw,hzero,hint0,_hint1,hscale⟩:=
    sevenCentralJointExists d.r s0 s1 d.B0 f a hr hs hB hf ha hrows' hlo hhi
  let s:=sevenCentralScaleCoord w
  let W:=sevenCentralActualPoint r c Ω b w
  let x:=sevenCentralRawInput d r W
  let v:=evalGraphReal sevenCubeOps x
  have hg:GraphRealizes sevenCubeOps x v:=evalGraphReal_realizes _ _ hTopo
  have hmem:W∈RealBox (sevenConeBoxLo d) (sevenConeBoxHi d):=
    sevenCentralActualPoint_mem d r c Ω s0 s1 b hwnd w hw
  have htrans:(sevenCentralF r).mulVec (rightPart (m:=36) (n:=38) W)=
        sevenCentralThetaVec (-c*s^2) (Ω*s^5)
          (sevenCentralEvenTarget s b) (sevenCentralOddTarget s b):=by
    change (sevenCentralF r).mulVec
      (rightPart (m:=36) (n:=38) (sevenCentralActualPoint r c Ω b w))=_
    rw [sevenCentralActualPoint,right_pack]
    exact sevenCentralOmegaTarget_inverse r c Ω s b htop.2.2.2.2
  apply sevenCubeGraphComputes c γ Ω s x v b hg (hs0.trans hint0) hγ hscale htop
  · have h:=sevenCentralRawInput_external d r W (0:Fin 38)
    change x 37=_ at h
    rw [h,htrans]
    rfl
  · have h:=sevenCentralRawInput_external d r W (1:Fin 38)
    change x 38=_ at h
    rw [h,htrans]
    rfl
  · intro j
    have h:=sevenCentralRawInput_external d r W (Fin.natAdd 2 j)
    change x (2+j.val+37)=_ at h
    rw [show 2+j.val+37=j.val+39 by omega] at h
    rw [h,htrans]
    simp only [sevenCentralThetaVec,Fin.addCases_right]
    exact sevenCentralTargetRow_exact s b j
  · exact hguard W hmem
  · have h21:=sevenCubeGraphInputActual x v hg (21:Fin 75)
    change v 21=x 21 at h21
    rw [h21]
    exact hkap W hmem
  · intro j
    exact congrFun hzero j

#print axioms sevenCentralComputes_from_checked_box
end
end ChapterSixVolume
end

-- SevenCentralNormalizedInput.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 12000

/-- Original central normalized affine inputs: x0,V0,L0 for the 37
physical inputs, and precisely F_r p, F_r diag(e) for 38 externals. -/
def sevenCentralNormalizedCenter (d:SevenConeBoxData) (r:ℝ) (i:ℕ):ℝ:=
  if h:i<37 then d.x0 ⟨i,h⟩ else if h':i<75 then
    (sevenCentralF r).mulVec d.p ⟨i-37,by omega⟩ else 0

def sevenCentralNormalizedRow (d:SevenConeBoxData) (r:ℝ) (i:ℕ):SevenConeJoin:=
  if h:i<37 then
    pack (fun j=>d.V0 ⟨i,h⟩ j*d.r j) (fun j=>d.L0 ⟨i,h⟩ j*d.e j)
  else if h':i<75 then
    pack (fun _=>0) (fun j=>sevenCentralF r ⟨i-37,by omega⟩ j*d.e j)
  else 0

theorem sevenCentralNormalizedInput_eq (d:SevenConeBoxData) (r:ℝ) (v:SevenConeJoin) (i:ℕ):
    sevenCentralRawInput d r (sevenConeNormalizedPoint d v) i=
      sevenCentralNormalizedCenter d r i+∑ j:Fin 74,sevenCentralNormalizedRow d r i j*v j:=by
  by_cases hi:i<37
  · simpa only [sevenCentralRawInput,sevenCentralNormalizedCenter,sevenCentralNormalizedRow,
      sevenConeBoxInput,sevenConeNormalizedCenter,sevenConeNormalizedRow,dite_eq_left hi] using
        sevenConeNormalizedInput_eq d v i
  · by_cases h':i<75
    · simp only [sevenCentralRawInput,sevenCentralNormalizedCenter,sevenCentralNormalizedRow,
        dite_eq_right hi,dite_eq_left h']
      change _=_+∑ j:Fin (36+38),_
      rw [Fin.sum_univ_add]
      simp only [sevenConeNormalizedPoint,normalized_pack_left,normalized_pack_right,
        zero_mul,Finset.sum_const_zero,zero_add,Matrix.mulVec,dotProduct,mul_add,Finset.sum_add_distrib,
        rightPart,mul_assoc]
    · simp [sevenCentralRawInput,sevenCentralNormalizedCenter,sevenCentralNormalizedRow,hi,h']

/-- Exact rational version of the literal original F_r. The only change
is coefficient type; the complete real matrix equality is proved. -/
def sevenCentralShiftQ (r:ℚ) (k l:ℕ):ℚ:=
  if k≤l ∧ k%2=l%2 then (Nat.choose (l/2) (k/2):ℚ)*r^((l-k)/2) else 0
def sevenCentralRhoQ (r:ℚ) (k:ℕ):ℚ:=
  if k%2=0 then -462*(Nat.choose 20 (k/2):ℚ)*r^(21-k/2) else 0
def sevenCentralXiQ (r:ℚ) (k:ℕ):ℚ:=
  if k%2=1 then (Nat.choose 19 (k/2):ℚ)*r^(19-k/2) else 0
def sevenCentralFQ (r:ℚ):Matrix (Fin 38) (Fin 38) ℚ:=
  @Fin.addCases 2 36 (fun _=>Fin 38→ℚ)
    (fun i j=>if j=Fin.castAdd 36 i then 1 else 0)
    (fun i=>@Fin.addCases 2 36 (fun _=>ℚ)
      (fun j=>if j=0 then sevenCentralRhoQ r (sevenGraphActiveIndex i)
        else sevenCentralXiQ r (sevenGraphActiveIndex i))
      (fun j=>sevenCentralShiftQ r (sevenGraphActiveIndex i) (sevenGraphActiveIndex j)))

theorem sevenCentralShiftQ_cast (r:ℚ) (k l:ℕ):
    (sevenCentralShiftQ r k l:ℝ)=sevenCentralSlotShift (r:ℝ) k l:=by
  by_cases h:k≤l ∧ k%2=l%2 <;>
    simp [sevenCentralShiftQ,sevenCentralSlotShift,h]
theorem sevenCentralRhoQ_cast (r:ℚ) (k:ℕ):
    (sevenCentralRhoQ r k:ℝ)=sevenCentralRhoColumn (r:ℝ) k:=by
  by_cases h:k%2=0 <;> simp [sevenCentralRhoQ,sevenCentralRhoColumn,h]
theorem sevenCentralXiQ_cast (r:ℚ) (k:ℕ):
    (sevenCentralXiQ r k:ℝ)=sevenCentralXiColumn (r:ℝ) k:=by
  by_cases h:k%2=1 <;> simp [sevenCentralXiQ,sevenCentralXiColumn,h]

theorem sevenCentralFQ_cast (r:ℚ) (i j:Fin 38):
    (sevenCentralFQ r i j:ℝ)=sevenCentralF (r:ℝ) i j:=by
  refine @Fin.addCases 2 36 (fun i=>(sevenCentralFQ r i j:ℝ)=sevenCentralF (r:ℝ) i j) ?_ ?_ i
  · intro a
    by_cases h:j=Fin.castAdd 36 a <;> simp [sevenCentralFQ,sevenCentralF,h]
  · intro a
    refine @Fin.addCases 2 36
      (fun j=>(sevenCentralFQ r (Fin.natAdd 2 a) j:ℝ)=sevenCentralF (r:ℝ) (Fin.natAdd 2 a) j) ?_ ?_ j
    · intro b
      by_cases h:b=0
      · simpa only [sevenCentralFQ,sevenCentralF,Fin.addCases_right,Fin.addCases_left,ite_eq_left h] using
          sevenCentralRhoQ_cast r (sevenGraphActiveIndex a)
      · simpa only [sevenCentralFQ,sevenCentralF,Fin.addCases_right,Fin.addCases_left,ite_eq_right h] using
          sevenCentralXiQ_cast r (sevenGraphActiveIndex a)
    · intro b
      simpa only [sevenCentralFQ,sevenCentralF,Fin.addCases_right] using
        sevenCentralShiftQ_cast r (sevenGraphActiveIndex a) (sevenGraphActiveIndex b)

#print axioms sevenCentralNormalizedInput_eq
#print axioms sevenCentralFQ_cast
end
end ChapterSixVolume
end

-- SevenCertifiedGoodJointCell.lean
section
open MeasureTheory Set
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 30000
set_option maxRecDepth 256
attribute [local irreducible] originalPrefixBad37 originalPhysicalCellGood samplePrefixBad sampleHighT sampleHighK physicalSampleRadius physicalSampleShift physicalSampleDirection sevenTGrid sevenKGrid

theorem physicalSampleCellGood_measurable (a:Fin 37) (b:Bool) (n k:ℕ) :
    MeasurableSet {p:SevenPhysicalSample | p.2∈originalPhysicalCellGood
      (physicalSampleRadius a p) (physicalSampleShift a b p) (physicalSampleDirection a b p) n k} := by
  rw [physicalSampleCellGood_eq]
  exact ((sampleHighT_measurable a) measurableSet_Ioc).inter (((sampleHighK_measurable a b) measurableSet_Ioc).inter (samplePrefixBad_measurable a b n k).compl)

#print axioms physicalSampleCellGood_measurable
end
end ChapterSixVolume
end

-- SevenCertifiedPhysicalChartMembership.lean
section
open MeasureTheory Set
open scoped ENNReal BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 150000
attribute [local irreducible] originalPrefixBad37 actualTKFamily originalPhysicalCellGood originalHighT originalHighK originalHighGamma originalHighDelta sevenTKChart sevenTGrid sevenKGrid sevenSign

theorem originalPhysicalCellGood_of_chart (R c:ℝ) (hR:0<R) (z:Fin 37→ℝ)
    (g d:Fin 2) (n k:ℕ) (t κ:ℝ)
    (ht:t∈Ioc (sevenTGrid n) (sevenTGrid (n+1)))
    (hk:κ∈Ioc (sevenKGrid k) (sevenKGrid (k+1)))
    (hf:z∉actualTKFamily n k (sevenSign g) (sevenSign d) (t,κ)) :
    sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ] ∈
      originalPhysicalCellGood R c z n k := by
  let u : Fin 2→ℝ := sevenTKChart R c (sevenSign g) (sevenSign d) ![t,κ]
  have hInv : originalHighT R u=t ∧ originalHighK R c u=κ ∧
    originalHighGamma R u=sevenSign g*t^2 ∧ originalHighDelta R c u=sevenSign d*t*κ :=
      originalHigh_inverse_cell_chart R c hR g d n k t κ ht hk
  have hf' : z∉originalPrefixBad37 (n+1) k (sevenSign g*t^2) (sevenSign d*t*κ) :=
    actualTKFamily_notMem n k (sevenSign g) (sevenSign d) t κ z hf
  exact originalPhysicalCellGood_of_inverse R c z n k u t κ (sevenSign g*t^2)
      (sevenSign d*t*κ) ht hk hInv.1 hInv.2.1 hInv.2.2.1 hInv.2.2.2 hf'


#print axioms originalPhysicalCellGood_of_chart
end
end ChapterSixVolume
end

-- SevenConeMode0Guard.lean
section
namespace ChapterSixVolume
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 4000000

theorem sevenMode0GuardMargin0 :
    sevenMode0WidthQ 0<sevenMode0CenterQ 0:=by decide +kernel

theorem sevenMode0GuardMargin4 :
    (2/11:ℚ)+sevenMode0WidthQ 4<sevenMode0CenterQ 4:=by decide +kernel

theorem sevenMode0_guard_pos (w:SevenConeJoin)
    (hw:w∈RealBox (sevenConeBoxLo sevenMode0Data) (sevenConeBoxHi sevenMode0Data)):
    0<evalGraphReal sevenConeOps (sevenConeBoxInput sevenMode0Data w) (sevenConeEnds[36]!):=by
  apply sevenConeBoxGuard_affine sevenMode0Data _ _ _ w hw
  · rw [sevenMode0Width_cast]
    change (sevenMode0WidthQ 0:ℝ)<(sevenMode0CenterQ 0:ℝ)
    exact_mod_cast sevenMode0GuardMargin0
  · rw [sevenMode0Width_cast]
    change (2/11:ℝ)+(sevenMode0WidthQ 4:ℝ)<(sevenMode0CenterQ 4:ℝ)
    have hcast := (Rat.cast_lt (K:=ℝ)).2 sevenMode0GuardMargin4
    push_cast at hcast
    exact hcast
  · exact sevenMode0_affine_margin.1

#print axioms sevenMode0_guard_pos
end
end ChapterSixVolume
end
