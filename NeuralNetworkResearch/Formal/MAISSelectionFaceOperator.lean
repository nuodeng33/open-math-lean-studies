import MAISSelectionEnergy
import MAISSelectionFaceTaylor
import Mathlib.Analysis.InnerProductSpace.Dual
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.InnerProductSpace.Symmetric

/-!
# O5: the quadratic operator of a frozen ReLU face

The face is given in Euclidean coordinates by a continuous linear map into the
actual parameter tables. Its velocity equation uses the actual Clarke inclusion,
the common tangent derivative and the centered-logit Taylor bound.
-/

open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionEnergy
open MAIS.SelectionFaceTaylor MAIS.SelectionTaylorRemainder
open InnerProductSpace
open scoped BigOperators

namespace MAIS.SelectionFaceOperator

noncomputable section

section Operator

variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]
  [NormedAddCommGroup F] [NormedSpace ℝ F]

def correlationBilinear (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) : E →L[ℝ] E →L[ℝ] ℝ :=
  (ContinuousLinearMap.compL ℝ E F ℝ (-ℓ₀)).comp B

/-- Riesz representation of the symmetrized negative linearized loss. -/
def operator (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) : E →L[ℝ] E :=
  continuousLinearMapOfBilin ((1 / 2 : ℝ) • (correlationBilinear B ℓ₀ + (correlationBilinear B ℓ₀).flip))

theorem operator_pairing (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) (x y : E) :
    inner ℝ (operator B ℓ₀ x) y = (-ℓ₀ (B x y) - ℓ₀ (B y x)) / 2 := by
  rw [operator, continuousLinearMapOfBilin_apply]
  simp [correlationBilinear]
  ring

theorem operator_symmetric (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) :
    (operator B ℓ₀).toLinearMap.IsSymmetric := by
  intro x y
  change inner ℝ (operator B ℓ₀ x) y = inner ℝ x (operator B ℓ₀ y)
  rw [real_inner_comm (operator B ℓ₀ y) x, operator_pairing, operator_pairing]
  ring

theorem operator_quadratic (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) (x : E) :
    inner ℝ (operator B ℓ₀ x) x = -ℓ₀ (quadratic B x) := by
  rw [operator_pairing, quadratic]
  ring

theorem fderiv_linearized_quadratic_apply (B : E →L[ℝ] E →L[ℝ] F) (ℓ₀ : F →L[ℝ] ℝ) (x y : E) :
    fderiv ℝ (ℓ₀ ∘ quadratic B) x y = -2 * inner ℝ (operator B ℓ₀ x) y := by
  rw [(ℓ₀.hasFDerivAt.comp x (hasFDerivAt_quadratic B x)).fderiv, operator_pairing]
  simp
  ring

end Operator

section Table

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

theorem mean_center (z : G → ℝ) : mean (center z) = 0 := by
  have hG : (Fintype.card G : ℝ) ≠ 0 := by exact_mod_cast Fintype.card_pos.ne'
  have hsum : (∑ c, center z c) = 0 := by
    unfold center mean
    simp only [Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ, nsmul_eq_mul]
    field_simp [hG]
    ring
  simp [mean, hsum]

private theorem center_center (z : G → ℝ) : center (center z) = center z := by
  funext c
  nth_rw 1 [center]
  rw [mean_center, sub_zero]

theorem crossEntropy_center (z : G → ℝ) (label : G) :
    crossEntropy (center z) label = crossEntropy z label := by
  rw [crossEntropy_eq_centered (center z), crossEntropy_eq_centered z]
  simp only [centeredLogPartition, center_center]

private theorem hasDerivAt_row_scale_zero (z : G → ℝ) (label : G) :
    HasDerivAt (fun t : ℝ => crossEntropy (fun c => t * z c) label) (-center z label) 0 := by
  have h := hasDerivAt_scaled_crossEntropy z label 0
  simpa [tiltedMean, mean, center, sub_eq_add_neg, add_comm] using h

/-- The actual table loss differential at zero is the negative centered correct-label mean. -/
theorem fderiv_tableLoss_zero (z : Tensor G) :
    fderiv ℝ tableLoss 0 z = -tableMean (fun a c => center (z a c) (a * c)) := by
  have hrow (a c : G) := hasDerivAt_row_scale_zero (z a c) (a * c)
  have htable := HasDerivAt.fun_sum (u := Finset.univ) (fun a _ =>
    HasDerivAt.fun_sum (u := Finset.univ) (fun c _ => hrow a c))
  have h₁ : HasDerivAt (fun t : ℝ => tableLoss (t • z))
      (-tableMean (fun a c => center (z a c) (a * c))) 0 := by
    convert htable.div_const ((Fintype.card G : ℝ) ^ 2) using 1
    simp [tableMean, Finset.sum_neg_distrib, neg_div]
  have hscale : HasDerivAt (fun t : ℝ => t • z) z 0 := by
    simpa using (hasDerivAt_id (0 : ℝ)).smul_const z
  have h₂ : HasFDerivAt tableLoss (fderiv ℝ tableLoss 0) ((0 : ℝ) • z) := by
    rw [zero_smul]
    exact ((contDiff_tableLoss (G := G)).differentiable (by norm_num) 0).hasFDerivAt
  have hc := h₂.comp_hasDerivAt (0 : ℝ) hscale
  have hc' : HasDerivAt (fun t : ℝ => tableLoss (t • z)) (fderiv ℝ tableLoss 0 z) 0 := by simpa using hc
  exact hc'.unique h₁

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [CompleteSpace E]

def faceBilinear (b : GateMask I G) (j : E →L[ℝ] Params I G) : E →L[ℝ] E →L[ℝ] Tensor G :=
  (centeredBilinear b).bilinearComp j j

def faceOperator (b : GateMask I G) (j : E →L[ℝ] Params I G) : E →L[ℝ] E :=
  operator (faceBilinear b j) (fderiv ℝ tableLoss 0)

omit [Group G] [CompleteSpace E] in
private theorem face_tensor (b : GateMask I G) (j : E →L[ℝ] Params I G) (x : E) :
    quadratic (faceBilinear b j) x = fun a c d => center (frozenLogits b (j x) a c) d :=
  quadratic_centeredBilinear b (j x)

theorem faceOperator_symmetric (b : GateMask I G) (j : E →L[ℝ] Params I G) :
    (faceOperator b j).toLinearMap.IsSymmetric :=
  operator_symmetric (faceBilinear b j) (fderiv ℝ tableLoss 0)

/-- The quadratic form is the actual centered correlation of the compatible mask. -/
theorem faceOperator_correlation (b : GateMask I G) (j : E →L[ℝ] Params I G) (x : E)
    (hb : ClosedAt b (j x)) :
    inner ℝ (faceOperator b j x) x = tableMean (fun a c => center (rawLogits (j x) a c) (a * c)) := by
  rw [faceOperator, operator_quadratic, fderiv_tableLoss_zero, neg_neg,
    face_tensor, frozen_eq_raw b (j x) hb]
  simp only [center_center]

omit [CompleteSpace E] in
theorem frozenObjective_on_euclidean_face (rate : ℝ) (b : GateMask I G) (j : E →L[ℝ] Params I G)
    (hmetric : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y) :
    frozenObjective rate b ∘ j = fun x => tableLoss (quadratic (faceBilinear b j) x) + rate * ‖x‖ ^ 2 := by
  funext x
  have hn : normSq (j x) = ‖x‖ ^ 2 := by
    rw [← euclideanCovector_apply_self, hmetric, real_inner_self_eq_norm_sq]
  simp [frozenObjective, tableLoss, face_tensor, crossEntropy_center, hn]

/-- The actual frozen face equation at a tangent Clarke velocity. `j` gives
Euclidean coordinates on the face. The error scales with the norm of the
actual centered logits, including where some or all leading terms cancel. -/
theorem exists_face_velocity_remainder (rate : ℝ) (b : GateMask I G) (j : E →L[ℝ] Params I G)
    (hmetric : ∀ x y, euclideanCovector (j x) (j y) = inner ℝ x y) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ x v : E,
      ClosedAt b (j x) → (∀ w : E, Tangent (j x) (j w)) →
      -euclideanCovector (j v) ∈ clarke rate (j x) →
      ‖quadratic (faceBilinear b j) x‖ < r →
      ∃ e : E, v = (2 : ℝ) • (faceOperator b j x - rate • x) + e ∧
        ‖e‖ ≤ K * ‖x‖ * ‖quadratic (faceBilinear b j) x‖ := by
  let B := faceBilinear b j
  obtain ⟨r, K, hr, hK, hrem⟩ := exists_relative_remainder_bound B tableLoss contDiff_tableLoss
  refine ⟨r, K, hr, hK, fun x v hb htan hcl hx => ?_⟩
  let D := fderiv ℝ (tableLoss ∘ quadratic B) x
  let D₀ := fderiv ℝ ((fderiv ℝ tableLoss 0) ∘ quadratic B) x
  let e := -(toDual ℝ E).symm (D - D₀)
  have he_norm : ‖e‖ = ‖D - D₀‖ := by
    dsimp only [e]
    rw [norm_neg, LinearIsometryEquiv.norm_map]
  refine ⟨e, ?_, he_norm.trans_le (hrem x hx)⟩
  have hLoss : DifferentiableAt ℝ (tableLoss ∘ quadratic B) x :=
    ((contDiff_tableLoss (G := G)).differentiable (by norm_num) (quadratic B x)).comp x
      (hasFDerivAt_quadratic B x).differentiableAt
  let realInner : E →L[ℝ] E →L[ℝ] ℝ := innerSL ℝ
  have hpen := (hasFDerivAt_quadratic realInner x).const_mul rate
  have hnorm : quadratic realInner = (fun z : E => ‖z‖ ^ 2) := by
    funext z
    exact real_inner_self_eq_norm_sq z
  rw [hnorm] at hpen
  have hTot := hLoss.hasFDerivAt.add hpen
  have hObj : fderiv ℝ (frozenObjective rate b ∘ j) x =
      D + rate • (realInner x + realInner.flip x) := by
    rw [frozenObjective_on_euclidean_face rate b j hmetric]
    exact hTot.fderiv
  have hf : DifferentiableAt ℝ (frozenObjective rate b) (j x) :=
    (smooth_frozenObjective rate b).differentiable (by norm_num) (j x)
  have hComp := (hf.hasFDerivAt.comp x j.hasFDerivAt).fderiv
  apply ext_inner_right ℝ
  intro w
  have hc := clarke_apply_tangent rate b (j x) (j w) hb (htan w) hcl
  have hcw : -inner ℝ v w = fderiv ℝ (frozenObjective rate b ∘ j) x w := by
    rw [hComp]
    simpa only [ContinuousLinearMap.neg_apply, hmetric, ContinuousLinearMap.comp_apply] using hc
  have hD₀ : D₀ w = -2 * inner ℝ (faceOperator b j x) w :=
    fderiv_linearized_quadratic_apply B (fderiv ℝ tableLoss 0) x w
  have hErr : inner ℝ e w = -(D w - D₀ w) := by
    dsimp only [e]
    rw [inner_neg_left, toDual_symm_apply, ContinuousLinearMap.sub_apply]
  rw [hObj] at hcw
  simp only [ContinuousLinearMap.add_apply, ContinuousLinearMap.smul_apply, smul_eq_mul,
    ContinuousLinearMap.flip_apply] at hcw
  change -inner ℝ v w = D w + rate * (inner ℝ x w + inner ℝ w x) at hcw
  rw [real_inner_comm x w] at hcw
  rw [inner_add_left, real_inner_smul_left, inner_sub_left, real_inner_smul_left, hErr]
  linarith only [hcw, hD₀]

#print axioms operator_symmetric
#print axioms fderiv_linearized_quadratic_apply
#print axioms fderiv_tableLoss_zero
#print axioms faceOperator_correlation
#print axioms frozenObjective_on_euclidean_face
#print axioms exists_face_velocity_remainder

end Table

section Coordinates

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

abbrev ParameterSpace (I G : Type*) := EuclideanSpace ℝ (I × Fin 3 × G)

/-- Unpack the three blocks of the Euclidean parameter vector. -/
def parameterTables : ParameterSpace I G →L[ℝ] Params I G :=
  (show ParameterSpace I G →ₗ[ℝ] Params I G from
    { toFun := fun x => (fun i a => x (i, 0, a), fun i a => x (i, 1, a), fun i a => x (i, 2, a))
      map_add' := fun _ _ => rfl
      map_smul' := fun _ _ => rfl }).toContinuousLinearMap

def packParameters (p : Params I G) : ParameterSpace I G :=
  WithLp.toLp 2 (fun i => if i.2.1 = 0 then p.1 i.1 i.2.2
    else if i.2.1 = 1 then p.2.1 i.1 i.2.2 else p.2.2 i.1 i.2.2)

omit [Group G] in
@[simp] theorem parameterTables_pack (p : Params I G) : parameterTables (packParameters p) = p := by
  rcases p with ⟨u, v, w⟩
  change ((fun i a => (if (0 : Fin 3) = 0 then u i a else if (0 : Fin 3) = 1 then v i a else w i a)),
    (fun i a => (if (1 : Fin 3) = 0 then u i a else if (1 : Fin 3) = 1 then v i a else w i a)),
    (fun i a => (if (2 : Fin 3) = 0 then u i a else if (2 : Fin 3) = 1 then v i a else w i a))) = (u, v, w)
  have h10 : (1 : Fin 3) ≠ 0 := by decide
  have h20 : (2 : Fin 3) ≠ 0 := by decide
  have h21 : (2 : Fin 3) ≠ 1 := by decide
  simp [h10, h20, h21]

omit [Group G] in
theorem parameterTables_metric (x y : ParameterSpace I G) :
    euclideanCovector (parameterTables x) (parameterTables y) = inner ℝ x y := by
  rw [SelectionEnergy.euclideanCovector_apply_coordinates, PiLp.inner_apply]
  simp only [Fintype.sum_prod_type, Fin.sum_univ_three]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ a, x (i, 0, a) * y (i, 0, a)) + (∑ a, x (i, 1, a) * y (i, 1, a)) +
    (∑ a, x (i, 2, a) * y (i, 2, a)) =
      (∑ a, inner ℝ (x (i, 0, a)) (y (i, 0, a))) + (∑ a, inner ℝ (x (i, 1, a)) (y (i, 1, a))) +
      (∑ a, inner ℝ (x (i, 2, a)) (y (i, 2, a)))
  simp [mul_comm]

/-- The subspace cut out by a selected family of homogeneous gate equations. -/
def gateEquationPlane (selected : I → G → G → Prop) : Submodule ℝ (ParameterSpace I G) where
  carrier := {x | ∀ i a c, selected i a c → gate (parameterTables x) i a c = 0}
  zero_mem' := by
    change ∀ i a c, selected i a c → gate (parameterTables 0) i a c = 0
    rw [map_zero]
    simp [gate]
  add_mem' := by
    intro x y hx hy
    change ∀ i a c, selected i a c → gate (parameterTables (x + y)) i a c = 0
    rw [map_add]
    intro i a c h
    have h₁ := hx i a c h
    have h₂ := hy i a c h
    simp only [gate, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  smul_mem' := by
    intro t x hx
    change ∀ i a c, selected i a c → gate (parameterTables (t • x)) i a c = 0
    rw [map_smul]
    intro i a c h
    have h₁ := hx i a c h
    simp only [gate, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at h₁ ⊢
    rw [← mul_add, h₁, mul_zero]

/-- The face through a point is defined by its tied gate equations. -/
def tiedPlane (p : Params I G) : Submodule ℝ (ParameterSpace I G) :=
  gateEquationPlane (fun i a c => gate p i a c = 0)

def tiedInclusion (p : Params I G) : tiedPlane p →L[ℝ] Params I G :=
  parameterTables.comp (tiedPlane p).subtypeL

def tiedCoordinates (p v : Params I G) (hv : Tangent p v) : tiedPlane p :=
  ⟨packParameters v, by
    change Tangent p (parameterTables (packParameters v))
    simpa using hv⟩

omit [Group G] in
@[simp] theorem tiedInclusion_apply (p v : Params I G) (hv : Tangent p v) :
    tiedInclusion p (tiedCoordinates p v hv) = v := parameterTables_pack v

set_option maxHeartbeats 1000000 in
omit [Group G] in
theorem tiedInclusion_metric (p : Params I G) (x y : tiedPlane p) :
    euclideanCovector (tiedInclusion p x) (tiedInclusion p y) = inner ℝ x y := by
  change euclideanCovector (parameterTables (x : ParameterSpace I G))
    (parameterTables (y : ParameterSpace I G)) = inner ℝ (x : ParameterSpace I G) (y : ParameterSpace I G)
  exact parameterTables_metric _ _

/-- The pointwise face equation in the canonical Euclidean coordinates of the
actual tied gate subspace. The tangent velocity and Clarke inclusion are the
hypotheses supplied almost everywhere by the trajectory. -/
theorem actual_face_velocity (rate : ℝ) (b : GateMask I G) (p : Params I G) (hb : ClosedAt b p) :
    let j := tiedInclusion p
    let x := tiedCoordinates p p (fun _ _ _ h => h)
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ v : Params I G, ∀ hv : Tangent p v,
      -euclideanCovector v ∈ clarke rate p → ‖quadratic (faceBilinear b j) x‖ < r →
      ∃ e : tiedPlane p, tiedCoordinates p v hv = (2 : ℝ) • (faceOperator b j x - rate • x) + e ∧
        ‖e‖ ≤ K * ‖x‖ * ‖quadratic (faceBilinear b j) x‖ := by
  dsimp only
  obtain ⟨r, K, hr, hK, hvel⟩ := exists_face_velocity_remainder rate b (tiedInclusion p) (tiedInclusion_metric p)
  refine ⟨r, K, hr, hK, fun v hv hcl hnorm => ?_⟩
  apply hvel _ _ _ _ _ hnorm
  · simpa using hb
  · intro w
    have hw : Tangent p (tiedInclusion p w) := w.property
    simpa using hw
  · simpa using hcl

#print axioms parameterTables_metric
#print axioms actual_face_velocity

end Coordinates

end

end MAIS.SelectionFaceOperator
