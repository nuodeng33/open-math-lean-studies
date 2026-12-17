module

public import MAISSelectionFaceOperator
public import MAISSelectionNonzeroLimit

@[expose] public section

/-! Uniform frozen-face velocity estimates for the actual finite ReLU trajectory. -/

open Filter MeasureTheory
open scoped Topology
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionEnergy MAIS.SelectionFace
open MAIS.SelectionFaceOperator MAIS.SelectionNonzeroLimit MAIS.SelectionTaylorRemainder

namespace MAIS.SelectionUniformFace

noncomputable section

variable {G I : Type*} [Group G] [Fintype G] [Fintype I]

abbrev FaceIndex (I G : Type*) := GateMask I G × GateMask I G

/-- The finite mask of gate equalities at an actual parameter point. -/
def tiedMask (p : Params I G) : GateMask I G := fun i a b => decide (gate p i a b = 0)

def MaskTangent (m : GateMask I G) (v : Params I G) : Prop :=
  ∀ i a b, m i a b = true → gate v i a b = 0

omit [Group G] [Fintype G] [Fintype I] in
theorem maskTangent_iff (p v : Params I G) : MaskTangent (tiedMask p) v ↔ Tangent p v := by
  simp [MaskTangent, tiedMask, Tangent]

/-- The ambient Euclidean plane specified by the tied mask alone. -/
def maskPlane (m : GateMask I G) : Submodule ℝ (ParameterSpace I G) where
  carrier := {x | MaskTangent m (parameterTables x)}
  zero_mem' := by
    change MaskTangent m (parameterTables 0)
    rw [map_zero]
    simp [MaskTangent, gate]
  add_mem' := by
    intro x y hx hy
    change MaskTangent m (parameterTables (x + y))
    rw [map_add]
    intro i a b hb
    have h₁ := hx i a b hb
    have h₂ := hy i a b hb
    simp only [gate, Prod.fst_add, Prod.snd_add, Pi.add_apply] at h₁ h₂ ⊢
    linarith only [h₁, h₂]
  smul_mem' := by
    intro s x hx
    change MaskTangent m (parameterTables (s • x))
    rw [map_smul]
    intro i a b hb
    have h₁ := hx i a b hb
    simp only [gate, Prod.smul_fst, Prod.smul_snd, Pi.smul_apply, smul_eq_mul] at h₁ ⊢
    rw [← mul_add, h₁, mul_zero]

omit [Group G] in
theorem maskPlane_eq_tiedPlane (p : Params I G) : maskPlane (tiedMask p) = tiedPlane p := by
  ext x
  exact maskTangent_iff p (parameterTables x)

def maskInclusion (m : GateMask I G) : maskPlane m →L[ℝ] Params I G :=
  parameterTables.comp (maskPlane m).subtypeL

def maskCoordinates (m : GateMask I G) (v : Params I G) (hv : MaskTangent m v) : maskPlane m :=
  ⟨packParameters v, by simpa [maskPlane] using hv⟩

omit [Group G] in
@[simp] theorem maskInclusion_coordinates (m : GateMask I G) (v : Params I G) (hv : MaskTangent m v) :
    maskInclusion m (maskCoordinates m v hv) = v := parameterTables_pack v

set_option maxHeartbeats 1000000 in
omit [Group G] in
theorem maskInclusion_metric (m : GateMask I G) (x y : maskPlane m) :
    euclideanCovector (maskInclusion m x) (maskInclusion m y) = inner ℝ x y := by
  change euclideanCovector (parameterTables (x : ParameterSpace I G))
    (parameterTables (y : ParameterSpace I G)) = inner ℝ (x : ParameterSpace I G) (y : ParameterSpace I G)
  exact parameterTables_metric _ _

theorem uniform_of_finite {ι : Type*} [Finite ι] (P : ι → ℝ → ℝ → Prop)
    (h : ∀ i, ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ P i r K)
    (hmono : ∀ i r r' K K', r ≤ r' → K' ≤ K → P i r' K' → P i r K) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ i, P i r K := by
  classical
  letI := Fintype.ofFinite ι
  have hlocal (f : Finset ι) : ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ i ∈ f, P i r K := by
    induction f using Finset.induction_on with
    | empty => exact ⟨1, 0, one_pos, le_rfl, by simp⟩
    | insert i f hi ih =>
      obtain ⟨r, K, hr, hK, hf⟩ := ih
      obtain ⟨r', K', hr', hK', hd⟩ := h i
      refine ⟨min r r', max K K', lt_min hr hr', hK.trans (le_max_left _ _), ?_⟩
      intro j hj
      rcases Finset.mem_insert.mp hj with rfl | hj
      · exact hmono _ _ _ _ _ (min_le_right _ _) (le_max_right _ _) hd
      · exact hmono _ _ _ _ _ (min_le_left _ _) (le_max_left _ _) (hf j hj)
  obtain ⟨r, K, hr, hK, hf⟩ := hlocal Finset.univ
  exact ⟨r, K, hr, hK, fun i => hf i (Finset.mem_univ _)⟩

def VelocityBound (rate : ℝ) (f : FaceIndex I G) (r K : ℝ) : Prop :=
  let j := maskInclusion f.2
  ∀ x v : maskPlane f.2, ClosedAt f.1 (j x) → (∀ w, Tangent (j x) (j w)) →
    -euclideanCovector (j v) ∈ clarke rate (j x) →
    ‖quadratic (faceBilinear f.1 j) x‖ < r →
    ∃ e : maskPlane f.2, v = (2 : ℝ) • (faceOperator f.1 j x - rate • x) + e ∧
      ‖e‖ ≤ K * ‖x‖ * ‖quadratic (faceBilinear f.1 j) x‖

/-- One radius and one error constant work for all active and tied masks. -/
theorem uniform_velocity_bound (rate : ℝ) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ f : FaceIndex I G, VelocityBound rate f r K := by
  apply uniform_of_finite (VelocityBound rate)
  · intro f
    exact exists_face_velocity_remainder rate f.1 (maskInclusion f.2) (maskInclusion_metric f.2)
  · intro f r r' K K' hr hK h x v hb ht hc hx
    obtain ⟨e, he, herr⟩ := h x v hb ht hc (hx.trans_le hr)
    exact ⟨e, he, herr.trans (mul_le_mul_of_nonneg_right
      (mul_le_mul_of_nonneg_right hK (norm_nonneg _)) (norm_nonneg _))⟩

omit [Group G] in
theorem face_quadratic_at_point (b : GateMask I G) (m : GateMask I G) (x : maskPlane m)
    (p : Params I G) (hx : maskInclusion m x = p) (hb : ClosedAt b p) :
    quadratic (faceBilinear b (maskInclusion m)) x = centeredLogits p := by
  change quadratic (SelectionFaceTaylor.centeredBilinear b) (maskInclusion m x) = centeredLogits p
  rw [hx]
  exact SelectionFaceTaylor.centeredBilinear_agrees b p hb

/-- The actual velocity in the mask plane, with the Euclidean parameter norm
and the actual centered tensor in the error bound. -/
def ActualFaceEquation (rate K : ℝ) (p v : Params I G) : Prop :=
  let f : FaceIndex I G := (maskAt p, tiedMask p)
  let j := maskInclusion f.2
  ∃ x y e : maskPlane f.2, j x = p ∧ j y = v ∧
    y = (2 : ℝ) • (faceOperator f.1 j x - rate • x) + e ∧
      ‖e‖ ≤ K * Real.sqrt (normSq p) * ‖centeredLogits p‖

set_option maxHeartbeats 1000000 in
theorem actual_face_equation_of_uniform {rate r K : ℝ} (hbound : ∀ f : FaceIndex I G, VelocityBound rate f r K)
    {p v : Params I G} (hv : Tangent p v) (hcl : -euclideanCovector v ∈ clarke rate p)
    (hnorm : ‖centeredLogits p‖ < r) : ActualFaceEquation rate K p v := by
  let f : FaceIndex I G := (maskAt p, tiedMask p)
  let j := maskInclusion f.2
  let x := maskCoordinates f.2 p ((maskTangent_iff p p).2 (fun _ _ _ h => h))
  let y := maskCoordinates f.2 v ((maskTangent_iff p v).2 hv)
  have hx : j x = p := maskInclusion_coordinates _ _ _
  have hy : j y = v := maskInclusion_coordinates _ _ _
  have hb : ClosedAt f.1 p := closedAt_maskAt p
  have ht (w : maskPlane f.2) : Tangent p (j w) := (maskTangent_iff p (j w)).1 w.property
  have hquad := face_quadratic_at_point f.1 f.2 x p hx hb
  have hcl' : -euclideanCovector (j y) ∈ clarke rate (j x) := by simpa only [hx, hy] using hcl
  have hb' : ClosedAt f.1 (j x) := by
    rw [hx]
    exact hb
  have ht' (w : maskPlane f.2) : Tangent (j x) (j w) := by
    rw [hx]
    exact ht w
  obtain ⟨e, he, herr⟩ := hbound f x y hb' ht' hcl' (by simpa only [hquad] using hnorm)
  have hs : normSq p = ‖x‖ ^ 2 := by
    rw [← hx, ← euclideanCovector_apply_self, maskInclusion_metric, real_inner_self_eq_norm_sq]
  exact ⟨x, y, e, hx, hy, he, by simpa only [hs, Real.sqrt_sq (norm_nonneg _), hquad] using herr⟩

/-- The equation holds almost everywhere at times with sufficiently small actual
centered logits, uniformly across possible mask switches. -/
theorem ae_actual_face_equation (rate : ℝ) (p v : ℝ → Params I G)
    (hvel : ∀ᵐ t : ℝ, HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ r K : ℝ, 0 < r ∧ 0 ≤ K ∧ ∀ᵐ t : ℝ,
      ‖centeredLogits (p t)‖ < r → ActualFaceEquation rate K (p t) (v t) := by
  obtain ⟨r, K, hr, hK, hbound⟩ := uniform_velocity_bound (G := G) (I := I) rate
  refine ⟨r, K, hr, hK, ?_⟩
  filter_upwards [hvel, hcl, ae_tangent_of_hasDerivAt p v] with _ ht hc htan hnorm
  exact actual_face_equation_of_uniform hbound (htan ht) hc hnorm

omit [Group G] in
theorem centeredLogits_zero : centeredLogits (0 : Params I G) = 0 := by
  funext a b c
  simp [centeredLogits, rawLogits, networkLogits, center, mean]

/-- For a trajectory converging to zero, the uniform small-logit condition is
met everywhere on a tail. The velocity equation then holds almost everywhere
on that tail. -/
theorem ae_actual_face_equation_on_shrinking_tail (rate : ℝ) (p v : ℝ → Params I G)
    (hp : Tendsto p atTop (𝓝 0))
    (hvel : ∀ᵐ t : ℝ, HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, -euclideanCovector (v t) ∈ clarke rate (p t)) :
    ∃ T K : ℝ, 0 ≤ K ∧ ∀ᵐ t : ℝ, T ≤ t → ActualFaceEquation rate K (p t) (v t) := by
  obtain ⟨r, K, hr, hK, hae⟩ := ae_actual_face_equation rate p v hvel hcl
  have hlim : Tendsto (fun t => ‖centeredLogits (p t)‖) atTop (𝓝 0) := by
    simpa only [centeredLogits_zero, norm_zero, Function.comp_def] using ((continuous_centeredLogits.tendsto _).comp hp).norm
  obtain ⟨T, hT⟩ := eventually_atTop.mp (hlim.eventually_lt_const hr)
  refine ⟨T, K, hK, ?_⟩
  filter_upwards [hae] with t ht htail
  exact ht (hT t htail)

#print axioms maskPlane_eq_tiedPlane
#print axioms uniform_velocity_bound
#print axioms actual_face_equation_of_uniform
#print axioms ae_actual_face_equation
#print axioms ae_actual_face_equation_on_shrinking_tail

end

end MAIS.SelectionUniformFace
