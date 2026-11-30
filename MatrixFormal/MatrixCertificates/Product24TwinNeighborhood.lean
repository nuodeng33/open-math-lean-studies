import MatrixCertificates.Product24TwinOpen
import MatrixCertificates.Product24TwinScale
import MatrixCertificates.Product24TwinBridge
import MatrixCertificates.MultiplicationRank32Coefficients

namespace MultiplicationBudget.Product24Twins
open Chart Filter Topology Polynomial
open scoped BigOperators
noncomputable section
set_option maxRecDepth 16000

/-- The coefficients of a real pair (false), or of a pair with real
midpoint and imaginary half-difference (true), in the original units. -/
def formCoeffs (t : Bool) (w : Fin 35 → ℝ) : R33 :=
  fun i => (scaled t 1 (Polynomial.C ∘ w) Polynomial.X).coeff i

private def grid : Matrix (Fin 33) (Fin 33) ℝ :=
  Matrix.vandermonde (fun i => 256*(evalIndex i : ℝ))
private def linearSample (v : R33) : R33 := (16:ℝ) • grid.mulVec v

private theorem linearSample_continuous : Continuous linearSample :=
  continuous_const.smul grid.mulVecLin.continuous_of_finiteDimensional

private theorem vandermonde_inj {n : ℕ} (v : Fin n → ℝ) (h : Function.Injective v) :
    Function.Injective (Matrix.vandermonde v).mulVec :=
  Matrix.mulVec_injective_of_isUnit ((Matrix.isUnit_iff_isUnit_det _).mpr
    (isUnit_iff_ne_zero.mpr (Matrix.det_vandermonde_ne_zero_iff.mpr h)))

private theorem linearSample_injective : Function.Injective linearSample := by
  have hi : Function.Injective evalIndex := by
    intro i j h
    have hmod : Nat.ModEq 101 (i.val * 58) (j.val * 58) := h
    have cancel := Nat.ModEq.cancel_right_of_coprime (by decide : Nat.gcd 101 58 = 1) hmod
    exact Fin.ext (cancel.eq_of_lt_of_lt (by omega) (by omega))
  have hg : Function.Injective grid.mulVec := by
    apply vandermonde_inj
    intro i j e
    apply hi
    have : (evalIndex i : ℝ) = (evalIndex j : ℝ) := by linarith
    exact_mod_cast this
  intro u v e
  apply hg
  funext i
  have h := congrFun e i
  change 16 * (grid.mulVec u i) = 16 * (grid.mulVec v i) at h
  linarith

private def rawWeights (t : Bool) (z : R33) := fun j => perturbedWeights t z j / 16

private theorem sample_coeffs (t : Bool) (z : R33) :
    linearSample (formCoeffs t (rawWeights t z)) = scaledSamples t z := by
  let w := rawWeights t z
  let p : Polynomial ℝ := scaled t 1 (Polynomial.C ∘ w) Polynomial.X
  have recover : (fun i => 16*w i) = perturbedWeights t z := by
    funext i
    dsimp [w,rawWeights]
    ring
  funext i
  let k := (evalIndex i : ℝ)
  have ev := scaled_map t (Polynomial.eval (256*k)) (fun _ _ => Polynomial.eval_add)
    (fun _ _ => Polynomial.eval_mul) (1 : Polynomial ℝ) (Polynomial.C ∘ w) Polynomial.X
  have ev' : p.eval (256*k) = scaled t 1 w (256*k) := by
    simpa [p, Function.comp_def] using ev
  have hdeg : p.natDegree < 33 := (scaled_degree t w).trans_lt (by decide)
  have sampling : grid.mulVec (formCoeffs t w) i = p.eval (256*k) := by
    rw [Polynomial.eval_eq_sum_range' hdeg _]
    change (∑ j : Fin 33, ((256*k)^j.val)*p.coeff j.val) = _
    rw [Fin.sum_univ_eq_sum_range (fun j : ℕ=>((256*k)^j)*p.coeff j) 33]
    exact Finset.sum_congr rfl fun _ _ => mul_comm ..
  change 16 * grid.mulVec (formCoeffs t w) i = scaled t 16 (perturbedWeights t z) k
  rw [sampling,ev',← recover,scaled_homogeneous]
  norm_num

/-- Coefficient vectors with both a pair of distinct real operands and a
conjugate pair having a nonzero imaginary operand coordinate. -/
def bothTypes : Set R33 := {v | ∃ w b : Fin 35 → ℝ,
  w 11 ≠ w 15 ∧ b 15 ≠ 0 ∧ formCoeffs false w = v ∧ formCoeffs true b = v}

def commonCoeffs : R33 := formCoeffs false (rawWeights false 0)

theorem commonCoeffs_eq_split : commonCoeffs = formCoeffs false splitWeights := by
  apply congrArg (formCoeffs false)
  funext j
  simp only [rawWeights,perturbedWeights_zero]
  fin_cases j <;> dsimp [num, splitOrigin, splitWeights] <;> norm_num

private def allowedOffsets (t : Bool) : Set R33 :=
  if t then {z | perturbedWeights t z 15 ≠ 0}
  else {z | perturbedWeights t z 11 ≠ perturbedWeights t z 15}

private theorem near_zero (t : Bool) : allowedOffsets t ∈ 𝓝 0 := by
  cases t with
  | false =>
    apply (isOpen_ne_fun (continuous_perturbedWeight false 11) (continuous_perturbedWeight false 15)).mem_nhds
    simp only [Set.mem_setOf_eq,perturbedWeights_zero]
    change ((112:ℤ):ℝ) ≠ ((-80:ℤ):ℝ)
    norm_num
  | true =>
    apply (isOpen_ne_fun (continuous_perturbedWeight true 15) continuous_const).mem_nhds
    simp only [Set.mem_setOf_eq,perturbedWeights_zero]
    change ((-96:ℤ):ℝ) ≠ 0
    norm_num

private theorem common_samples (t : Bool) : scaledSamples t 0 = linearSample commonCoeffs := by
  rw [commonCoeffs,sample_coeffs]
  funext i
  simp only [scaledSamples_zero,scaled_origin_target]

/-- A whole Euclidean neighborhood of this explicit coefficient vector admits
both real forms. The conjugate form is identified with the native complex
product24 wire by `scaled_twist_wire`. -/
theorem both_types_neighborhood : bothTypes ∈ 𝓝 commonCoeffs := by
  have h (t : Bool) : linearSample ⁻¹' (scaledSamples t '' allowedOffsets t) ∈ 𝓝 commonCoeffs := by
    apply linearSample_continuous.continuousAt.preimage_mem_nhds
    rw [← common_samples t]
    exact scaledSamples_image_mem_nhds t (near_zero t)
  filter_upwards [h false,h true] with v hv hw
  obtain ⟨z,hz,ez⟩ := hv
  obtain ⟨u,hu,eu⟩ := hw
  refine ⟨rawWeights false z,rawWeights true u,?_,?_,?_,?_⟩
  · change perturbedWeights false z 11 ≠ perturbedWeights false z 15 at hz
    dsimp [rawWeights]
    exact fun e => hz (by linarith)
  · change perturbedWeights true u 15 ≠ 0 at hu
    dsimp [rawWeights]
    exact div_ne_zero hu (by norm_num)
  · exact linearSample_injective ((sample_coeffs false z).trans ez)
  · exact linearSample_injective ((sample_coeffs true u).trans eu)

#print axioms both_types_neighborhood
end
end MultiplicationBudget.Product24Twins
