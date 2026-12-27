import JetWords.Regions.Link09
import SevenCubeTopological

-- JetWords.SevenRational.lean
section
open scoped BigOperators
namespace ChapterSixVolume
noncomputable section
set_option maxHeartbeats 4000000
set_option maxRecDepth 16000

/-- The same rational affine input data as the original dyadic setup.
The original B0 is carried separately, since it is not part of the
forward graph input. -/
structure SevenCentralRatInputs where
  x0:Fin 37→ℚ
  V0:Fin 37→Fin 36→ℚ
  L0:Fin 37→Fin 38→ℚ
  p:Fin 38→ℚ
  e:Fin 38→ℚ
  r:Fin 36→ℚ

def SevenCentralRatInputs.real (d:SevenCentralRatInputs) (B0:Matrix (Fin 36) (Fin 36) ℝ):SevenConeBoxData:=
  ⟨fun i=>d.x0 i,fun i j=>d.V0 i j,fun i j=>d.L0 i j,B0,
   fun j=>d.p j,fun j=>d.e j,fun i=>d.r i⟩

def sevenCentralNormCenterQ (d:SevenCentralRatInputs) (r:ℚ) (i:ℕ):ℚ:=
  if h:i<37 then d.x0 ⟨i,h⟩ else if h':i<75 then
    (sevenCentralFQ r).mulVec d.p ⟨i-37,by omega⟩ else 0

def sevenCentralNormRowQ (d:SevenCentralRatInputs) (r:ℚ) (i:ℕ) (j:Fin 74):ℚ:=
  if h:i<37 then
    @Fin.addCases 36 38 (fun _=>ℚ) (fun a=>d.V0 ⟨i,h⟩ a*d.r a)
      (fun a=>d.L0 ⟨i,h⟩ a*d.e a) j
  else if h':i<75 then
    @Fin.addCases 36 38 (fun _=>ℚ) (fun _=>0)
      (fun a=>sevenCentralFQ r ⟨i-37,by omega⟩ a*d.e a) j
  else 0

theorem sevenCentralNormCenterQ_cast (d:SevenCentralRatInputs) (B0:Matrix (Fin 36) (Fin 36) ℝ)
    (r:ℚ) (i:ℕ):
    (sevenCentralNormCenterQ d r i:ℝ)=sevenCentralNormalizedCenter (d.real B0) (r:ℝ) i:=by
  by_cases h:i<37
  · simp [sevenCentralNormCenterQ,sevenCentralNormalizedCenter,SevenCentralRatInputs.real,h]
  · by_cases h':i<75
    · simp only [sevenCentralNormCenterQ,sevenCentralNormalizedCenter,dite_eq_right h,dite_eq_left h',
        Matrix.mulVec,dotProduct,SevenCentralRatInputs.real,Rat.cast_sum,Rat.cast_mul,sevenCentralFQ_cast]
    · simp [sevenCentralNormCenterQ,sevenCentralNormalizedCenter,h,h']

theorem sevenCentralNormRowQ_cast (d:SevenCentralRatInputs) (B0:Matrix (Fin 36) (Fin 36) ℝ)
    (r:ℚ) (i:ℕ) (j:Fin 74):
    (sevenCentralNormRowQ d r i j:ℝ)=sevenCentralNormalizedRow (d.real B0) (r:ℝ) i j:=by
  refine @Fin.addCases 36 38 (fun j=>(sevenCentralNormRowQ d r i j:ℝ)=
    sevenCentralNormalizedRow (d.real B0) (r:ℝ) i j) ?_ ?_ j
  · intro a
    by_cases h:i<37
    · simp [sevenCentralNormRowQ,sevenCentralNormalizedRow,SevenCentralRatInputs.real,h,
        normalized_pack_left,Rat.cast_mul]
    · by_cases h':i<75 <;> simp [sevenCentralNormRowQ,sevenCentralNormalizedRow,h,h',normalized_pack_left]
  · intro a
    by_cases h:i<37
    · simp [sevenCentralNormRowQ,sevenCentralNormalizedRow,SevenCentralRatInputs.real,h,
        normalized_pack_right,Rat.cast_mul]
    · by_cases h':i<75
      · simp [sevenCentralNormRowQ,sevenCentralNormalizedRow,SevenCentralRatInputs.real,h,h',
          normalized_pack_right,Rat.cast_mul,sevenCentralFQ_cast]
      · simp [sevenCentralNormRowQ,sevenCentralNormalizedRow,h,h']
#print axioms sevenCentralNormCenterQ_cast
#print axioms sevenCentralNormRowQ_cast
end
end ChapterSixVolume
end
