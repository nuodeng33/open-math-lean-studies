import RawGauge
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section
set_option maxHeartbeats 1000000

lemma continuous_slots (m j i : ℕ) : Continuous (fun z : RawWeights m => slots m z j i) := by
  unfold slots
  split
  · exact continuous_apply _
  · exact continuous_const

lemma continuous_topWire (m j : ℕ) : Continuous (fun z : RawWeights m => topWire (slots m z) j) := by
  induction j with
  | zero =>
    have h : (fun z : RawWeights m => topWire (slots m z) 0) = fun _ => (1:ℝ) := by
      funext z; simp [topWire,wire]
    rw [h]
    exact continuous_const
  | succ j ih =>
    simp only [topWire_succ,operandTop]
    exact ((continuous_slots m _ _).mul ih).mul ((continuous_slots m _ _).mul ih)

lemma continuous_actualScales (m : ℕ) : Continuous (actualScales m) := by
  apply continuous_pi
  intro k
  unfold actualScales
  split
  · unfold operandTop
    exact (continuous_slots m _ _).mul (continuous_topWire m _)
  · exact continuous_const

lemma continuous_gaugeRaw (m : ℕ) :
    Continuous (fun p : ScaleSource m × RawWeights m => gaugeRaw m p.1.val p.2) := by
  apply continuous_pi
  intro k
  let j := k.val/(m+2)
  let i := k.val%(m+2)
  change Continuous (fun p : ScaleSource m × RawWeights m => gaugeRows m p.1.val (slots m p.2) j i)
  have hscale (k : ℕ) : Continuous (fun p : ScaleSource m × RawWeights m => p.1.val k) :=
    (continuous_apply k).comp (continuous_subtypeVal.comp continuous_fst)
  have hd : Continuous (fun p : ScaleSource m × RawWeights m => registerScale p.1.val i) := by
    unfold registerScale
    split
    · exact continuous_const
    · exact (hscale _).mul (hscale _)
  have hr : Continuous (fun p : ScaleSource m × RawWeights m => rowScale m p.1.val j) := by
    unfold rowScale
    split
    · exact hscale _
    · exact continuous_const
  have hz := (continuous_slots m j i).comp (continuous_snd : Continuous (fun p : ScaleSource m × RawWeights m => p.2))
  unfold gaugeRows
  split
  · exact (hr.mul hz).div hd (fun p => registerScale_nonzero _ p.1.property.1 i)
  · exact hz

def scaleInverse (m : ℕ) (s : ScaleSource m) : ScaleSource m :=
  ⟨fun k => (s.val k)⁻¹,fun k => inv_ne_zero (s.property.1 k),fun k hk => by simp [s.property.2 k hk]⟩

lemma continuous_scaleInverse (m : ℕ) : Continuous (scaleInverse m) := by
  apply Continuous.subtype_mk
  apply continuous_pi
  intro k
  exact ((continuous_apply k).comp continuous_subtypeVal).inv₀ (fun s : ScaleSource m => s.property.1 k)

def actualScalePoint (m : ℕ) (z : {z : RawWeights m // z ∈ fullDegree m}) : ScaleSource m :=
  ⟨actualScales m z.val,actualScales_nonzero z.property,
    fun k hk => by simp [actualScales,not_lt.mpr hk]⟩

lemma continuous_actualScalePoint (m : ℕ) : Continuous (actualScalePoint m) :=
  ((continuous_actualScales m).comp continuous_subtypeVal).subtype_mk _

lemma continuous_normalizedRaw (m : ℕ) :
    Continuous (fun z : {z : RawWeights m // z ∈ fullDegree m} => normalizedRaw m z.val) := by
  change Continuous (fun z : {z : RawWeights m // z ∈ fullDegree m} =>
    gaugeRaw m (scaleInverse m (actualScalePoint m z)).val z.val)
  exact (continuous_gaugeRaw m).comp
    (((continuous_scaleInverse m).comp (continuous_actualScalePoint m)).prodMk continuous_subtypeVal)

/-- Exact full-degree raw coefficient homeomorphism, separating normalized
source and independent nonzero leading operand scales. All padding retained. -/
def rawNormalizationHomeo (m : ℕ) : {z : RawWeights m // z ∈ fullDegree m} ≃ₜ
    (NormalizedSource m × ScaleSource m) where
  toEquiv := rawNormalizationEquiv m
  continuous_toFun := by
    change Continuous (fun z : {z : RawWeights m // z ∈ fullDegree m} =>
      ((⟨normalizedRaw m z.val,normalizedRaw_mem z.property⟩ : NormalizedSource m),actualScalePoint m z))
    exact ((continuous_normalizedRaw m).subtype_mk _).prodMk (continuous_actualScalePoint m)
  continuous_invFun := by
    change Continuous (fun p : NormalizedSource m × ScaleSource m =>
      (⟨gaugeRaw m p.2.val p.1.val,by
        change rawMap m (gaugeRaw m p.2.val p.1.val) (Fin.last (2^m)) ≠ 0
        rw [rawMap_gauge m _ _ p.2.property.1]
        exact p.1.property.1⟩ : {z : RawWeights m // z ∈ fullDegree m}))
    exact ((continuous_gaugeRaw m).comp (continuous_snd.prodMk
      (continuous_subtypeVal.comp continuous_fst))).subtype_mk _

theorem rawNormalization_output_eq (m : ℕ) (z : {z : RawWeights m // z ∈ fullDegree m}) :
    rawMap m (rawNormalizationHomeo m z).1.val = rawMap m z.val :=
  rawMap_gauge m _ _ (fun k => inv_ne_zero (actualScales_nonzero z.property k))

/-- Normalized rows have the original pivot entries one and the readout
coefficient equals the true leading output. -/
lemma normalized_topWire {m : ℕ} (z : NormalizedSource m) :
    ∀ j ≤ m, topWire (slots m z.val) j = 1 := by
  intro j hj
  induction j with
  | zero => simp [topWire,wire]
  | succ j ih =>
    rw [topWire_succ]
    have h0 := z.property.2 (2*j)
    have h1 := z.property.2 (2*j+1)
    simp only [actualScales,ite_eq_left (show 2*j<2*m by omega),
      ite_eq_left (show 2*j+1<2*m by omega),
      show 2*j/2=j by omega,show 2*j%2=0 by omega,
      show (2*j+1)/2=j by omega,show (2*j+1)%2=1 by omega] at h0 h1
    rw [h0,h1,mul_one]

theorem normalized_pivots {m : ℕ} (z : NormalizedSource m) {j b : ℕ}
    (hj : j<m) (hb : b<2) : slots m z.val (2*j+b) (j+1) = 1 := by
  have h := z.property.2 (2*j+b)
  simp only [actualScales,ite_eq_left (show 2*j+b<2*m by omega),
    show (2*j+b)/2=j by omega,show (2*j+b)%2=b by omega,
    operandTop,normalized_topWire z j hj.le,mul_one] at h
  exact h

theorem normalized_readout_top {m : ℕ} (z : NormalizedSource m) :
    rawMap m z.val (Fin.last (2^m)) = slots m z.val (2*m) (m+1) := by
  unfold rawMap rawPoly
  rw [Fin.val_last,readout_top,normalized_topWire z m le_rfl,mul_one]

end
end MF01.General
