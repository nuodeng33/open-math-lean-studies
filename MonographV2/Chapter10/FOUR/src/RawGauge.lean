import ScaleGauge
open Set Filter Topology Polynomial SignBudget
open SignBudget.Pencil SignBudget.Pencil.Compiler
namespace MF01.General
noncomputable section

def gaugeRaw (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m) : RawWeights m :=
  encode m (gaugeRows m s (slots m z))

lemma slots_gaugeRaw (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m)
    {j i : ℕ} (hj : j < 2*m+1) (hi : i < m+2) :
    slots m (gaugeRaw m s z) j i = gaugeRows m s (slots m z) j i :=
  slots_encode _ _ hj hi

lemma decoded_row_lt (m : ℕ) (i : Fin (width m)) : i.val/(m+2) < 2*m+1 := by
  apply (Nat.div_lt_iff_lt_mul (by omega)).mpr
  exact i.isLt

lemma decoded_col_lt (m : ℕ) (i : Fin (width m)) : i.val%(m+2) < m+2 :=
  Nat.mod_lt _ (by omega)

lemma encode_slots_exact (m : ℕ) (z : RawWeights m) : encode m (slots m z) = z := by
  funext i
  unfold encode slots
  have h : (m+2)*(i.val/(m+2))+i.val%(m+2) = i.val := Nat.div_add_mod _ _
  simp only [h,dite_eq_left i.isLt]

lemma gaugeRaw_inv (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m) (hs : ∀ j, s j ≠ 0) :
    gaugeRaw m (fun j => (s j)⁻¹) (gaugeRaw m s z) = z := by
  funext k
  let j := k.val/(m+2)
  let i := k.val%(m+2)
  have hj := decoded_row_lt m k
  have hi := decoded_col_lt m k
  change gaugeRows m (fun j => (s j)⁻¹) (slots m (gaugeRaw m s z)) j i = z k
  unfold gaugeRows
  rw [slots_gaugeRaw m s z hj hi]
  change gaugeRows m (fun j => (s j)⁻¹) (gaugeRows m s (slots m z)) j i = z k
  rw [gaugeRows_inverse m s (slots m z) hs]
  exact congrFun (encode_slots_exact m z) k

theorem rawMap_gauge (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m) (hs : ∀ j, s j ≠ 0) :
    rawMap m (gaugeRaw m s z) = rawMap m z := by
  funext i
  unfold rawMap rawPoly gaugeRaw
  rw [weights_slots_encode,readout_encode,readout_gauge m s _ hs]

theorem rawOperandTop_gauge (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m)
    (hs : ∀ j, s j ≠ 0) {j b : ℕ} (hj : j<m) (hb : b<2) :
    operandTop (slots m (gaugeRaw m s z)) j b = s (2*j+b)*operandTop (slots m z) j b := by
  have he : operandTop (slots m (gaugeRaw m s z)) j b =
      operandTop (gaugeRows m s (slots m z)) j b := by
    unfold operandTop
    rw [slots_gaugeRaw _ _ _ (by omega : 2*j+b<2*m+1) (by omega : j+1<m+2)]
    have hwire : wire X (weights (slots m (gaugeRaw m s z))) j =
        wire X (weights (gaugeRows m s (slots m z))) j :=
      wire_congr X (by
        intro k i hk hi
        unfold weights row
        rw [slots_gaugeRaw _ _ _ (by omega : k<2*m+1) (by omega : i<m+2)])
    unfold topWire
    rw [hwire]
  rw [he,operandTop_gauge m s _ hs hj hb]

/-- Actual independent operand leading scales, with passive indices fixed to one. -/
def actualScales (m : ℕ) (z : RawWeights m) (k : ℕ) : ℝ :=
  if k<2*m then operandTop (slots m z) (k/2) (k%2) else 1

lemma actualScales_nonzero {m : ℕ} {z : RawWeights m} (hz : z ∈ fullDegree m) :
    ∀ k, actualScales m z k ≠ 0 := by
  intro k
  unfold actualScales
  split
  · rename_i hk
    have hh := (fullDegree_forces_gates hz).2.2 (k/2) (by omega)
    have h : k%2=0 ∨ k%2=1 := by omega
    rcases h with h|h
    · simpa [h] using hh.1
    · simpa [h] using hh.2
  · norm_num

lemma actualScales_gauge (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m)
    (hs : ∀ j, s j ≠ 0) (k : ℕ) (hk : k<2*m) :
    actualScales m (gaugeRaw m s z) k = s k * actualScales m z k := by
  simp only [actualScales,hk,ite_true]
  rw [rawOperandTop_gauge m s z hs (by omega) (by omega),show 2*(k/2)+k%2=k by omega]

def normalizedRaw (m : ℕ) (z : RawWeights m) : RawWeights m :=
  gaugeRaw m (fun k => (actualScales m z k)⁻¹) z

abbrev NormalizedSource (m : ℕ) :=
  {z : RawWeights m // z ∈ fullDegree m ∧ ∀ k, actualScales m z k = 1}

abbrev ScaleSource (m : ℕ) :=
  {s : ℕ → ℝ // (∀ k, s k ≠ 0) ∧ ∀ k, 2*m ≤ k → s k=1}

lemma normalizedRaw_mem {m : ℕ} {z : RawWeights m} (hz : z ∈ fullDegree m) :
    normalizedRaw m z ∈ fullDegree m ∧ ∀ k, actualScales m (normalizedRaw m z) k = 1 := by
  let s := fun k => (actualScales m z k)⁻¹
  have hs : ∀ k, s k ≠ 0 := fun k => inv_ne_zero (actualScales_nonzero hz k)
  refine ⟨?_,?_⟩
  · unfold normalizedRaw fullDegree
    change rawMap m (gaugeRaw m s z) (Fin.last (2^m)) ≠ 0
    rw [rawMap_gauge m s z hs]
    exact hz
  · intro k
    by_cases hk : k<2*m
    · change actualScales m (gaugeRaw m s z) k = 1
      rw [actualScales_gauge m s z hs k hk]
      exact inv_mul_cancel₀ (actualScales_nonzero hz k)
    · simp [actualScales,hk]

lemma gaugeRaw_inv' (m : ℕ) (s : ℕ → ℝ) (z : RawWeights m) (hs : ∀ j, s j ≠ 0) :
    gaugeRaw m s (gaugeRaw m (fun j => (s j)⁻¹) z) = z := by
  simpa only [inv_inv] using gaugeRaw_inv m (fun j => (s j)⁻¹) z (fun j => inv_ne_zero (hs j))

/-- Algebraic triangular normalization: one independent leading scale per active
operand row; normalized rows have leading coefficients one. No raw padding lost. -/
def rawNormalizationEquiv (m : ℕ) : {z : RawWeights m // z ∈ fullDegree m} ≃
    (NormalizedSource m × ScaleSource m) where
  toFun z := (⟨normalizedRaw m z.val,normalizedRaw_mem z.property⟩,
    ⟨actualScales m z.val,actualScales_nonzero z.property,fun k hk => by simp [actualScales,not_lt.mpr hk]⟩)
  invFun p := ⟨gaugeRaw m p.2.val p.1.val,by
    change rawMap m (gaugeRaw m p.2.val p.1.val) (Fin.last (2^m)) ≠ 0
    rw [rawMap_gauge m _ _ p.2.property.1]
    exact p.1.property.1⟩
  left_inv z := by
    apply Subtype.ext
    exact gaugeRaw_inv' m (actualScales m z.val) z.val (actualScales_nonzero z.property)
  right_inv p := by
    have he : actualScales m (gaugeRaw m p.2.val p.1.val) = p.2.val := by
      funext k
      by_cases hk : k<2*m
      · rw [actualScales_gauge m _ _ p.2.property.1 k hk,p.1.property.2 k,mul_one]
      · rw [p.2.property.2 k (by omega)]
        simp [actualScales,hk]
    apply Prod.ext
    · apply Subtype.ext
      change gaugeRaw m (fun k => (actualScales m (gaugeRaw m p.2.val p.1.val) k)⁻¹)
        (gaugeRaw m p.2.val p.1.val) = p.1.val
      rw [he,gaugeRaw_inv m _ _ p.2.property.1]
    · exact Subtype.ext he

end
end MF01.General
