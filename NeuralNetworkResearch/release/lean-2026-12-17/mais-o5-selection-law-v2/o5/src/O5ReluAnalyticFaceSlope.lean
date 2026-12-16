import Batteries.Tactic.OpenPrivate
import O5ReluLocalSlopeBridge
import O5AnalyticSlopeSchema

/-! Nearby ReLU trajectories can switch faces, but a sufficiently small
neighborhood of a basepoint uses only closed face planes containing
that basepoint. On each such plane the gradient is the actual tangent
Clarke velocity. -/
open Filter Set InnerProductSpace
open scoped Topology Interval
open MAIS.Decay MAIS.SelectionRadial MAIS.SelectionFace MAIS.SelectionUniformFace
open MAIS.SelectionFaceOperator MAIS.SelectionEnergy MAIS.O5ExponentialAngular MAIS.O5Regular
open MAIS.O5AnalyticSlope
open private MAIS.O5ExponentialAngular.parameterUnpack_apply from O5ReluPhysicalPackedFlow

namespace MAIS.O5ReluAnalyticSlope
noncomputable section
variable {I G : Type} [Group G] [Fintype G] [Fintype I]

def compatibleFace (f : FaceIndex I G) (p : Params I G) : Prop :=
  ClosedAt f.1 p ∧ MaskTangent f.2 p

theorem actual_face_compatible (p : Params I G) : compatibleFace (physicalIndex p) p :=
  ⟨closedAt_maskAt p, (maskTangent_iff p p).mpr (fun _ _ _ h => h)⟩

theorem eventually_actual_face_compatible_center (q : Params I G) :
    ∀ᶠ y in 𝓝 q, compatibleFace (physicalIndex y) q := by
  have hg (i : I) (a b : G) : Continuous (fun p : Params I G => gate p i a b) := by
    unfold gate
    fun_prop
  have hEach (i : I) (a b : G) : ∀ᶠ p in 𝓝 q,
      (0 < gate q i a b → 0 < gate p i a b) ∧ (gate q i a b < 0 → gate p i a b < 0) := by
    apply Filter.Eventually.and
    · by_cases h : 0 < gate q i a b
      · exact ((hg i a b).continuousAt.tendsto.eventually_const_lt h).mono fun _ hp _ => hp
      · exact .of_forall fun _ hp => (h hp).elim
    · by_cases h : gate q i a b < 0
      · exact ((hg i a b).continuousAt.tendsto.eventually_lt_const h).mono fun _ hp _ => hp
      · exact .of_forall fun _ hp => (h hp).elim
  have hFin : ∀ᶠ p in 𝓝 q, ∀ k : I × G × G, k ∈ (Set.univ : Set (I × G × G)) →
      (0 < gate q k.1 k.2.1 k.2.2 → 0 < gate p k.1 k.2.1 k.2.2) ∧
      (gate q k.1 k.2.1 k.2.2 < 0 → gate p k.1 k.2.1 k.2.2 < 0) :=
    (Filter.eventually_all_finite (Set.finite_univ (α := I × G × G))).2
    (fun (i,a,b) _ => hEach i a b)
  filter_upwards [hFin] with p hp
  constructor
  · intro i a b
    change if decide (0 ≤ gate p i a b) then 0 ≤ gate q i a b else gate q i a b ≤ 0
    have h := hp (i,a,b) (mem_univ _)
    by_cases hP : 0 ≤ gate p i a b
    · simp only [hP,decide_true,if_true]
      by_contra! hc
      exact hP.not_gt (h.2 hc)
    · simp only [hP,decide_false,Bool.false_eq_true,if_false]
      by_contra! hc
      exact hP (h.1 hc).le
  · intro i a b ht
    change decide (gate p i a b = 0) = true at ht
    rw [decide_eq_true_eq] at ht
    have h := hp (i,a,b) (mem_univ _)
    rw [ht] at h
    exact le_antisymm (le_of_not_gt (fun hq => lt_irrefl _ (h.1 hq)))
      (le_of_not_gt (fun hq => lt_irrefl _ (h.2 hq)))

theorem actual_face_slope_at_compatible_center (rate : ℝ) (q : Params I G) (f : FaceIndex I G)
    (hf : compatibleFace f q) (hKL : SmallFiniteDimensionalAnalyticSlope) :
    ∃ r α C : ℝ, 0 < r ∧ 0 ≤ α ∧ α < 1 ∧ 0 < C ∧
      ∀ y w : Params I G, physicalIndex y = f →
        dist (parameterUnpack y) (parameterUnpack q) ≤ r →
        Tangent y w → -euclideanCovector w ∈ clarke rate y →
          |objective rate y-objective rate q|^α ≤ C*Real.sqrt (normSq w) := by
  let j := maskInclusion f.2
  let g := fun x => frozenObjective rate f.1 (j x)
  let z := maskCoordinates f.2 q hf.2
  have hz : j z = q := maskInclusion_coordinates _ _ _
  have hZ := (analytic_face_extension j rate f.1).1 z (mem_univ _)
  obtain ⟨r,hr,α,hα,hα',C,hC,hS⟩ := hKL (maskPlane f.2) g z hZ
  refine ⟨r,α,C,hr,hα,hα',hC,?_⟩
  intro y w hy hd hwt hc
  have hyC : compatibleFace f y := hy ▸ actual_face_compatible y
  have hwt' : MaskTangent f.2 w := by
    rw [← hy]
    exact (maskTangent_iff y w).mpr hwt
  let x := maskCoordinates f.2 y hyC.2
  let vo := maskCoordinates f.2 w hwt'
  have hx : j x = y := maskInclusion_coordinates _ _ _
  have hw : j vo = w := maskInclusion_coordinates _ _ _
  have hD : dist x z ≤ r := by
    change dist (packParameters y) (packParameters q) ≤ r
    rwa [← MAIS.O5ExponentialAngular.parameterUnpack_apply,
      ← MAIS.O5ExponentialAngular.parameterUnpack_apply]
  have hNorm : ‖vo‖ = Real.sqrt (normSq w) := by
    change ‖packParameters w‖ = _
    rw [← MAIS.O5ExponentialAngular.parameterUnpack_apply]
    exact (Real.sqrt_sq (norm_nonneg _)).symm.trans (congrArg Real.sqrt (packed_sq_norm w))
  have hXF : g x = objective rate y := by
    have hh := (analytic_face_extension j rate f.1).2 (show ClosedAt f.1 (j x) by simpa only [hx] using hyC.1)
    exact hh.symm.trans (congrArg (objective rate) hx)
  have hZF : g z = objective rate q := by
    have hh := (analytic_face_extension j rate f.1).2 (show ClosedAt f.1 (j z) by simpa only [hz] using hf.1)
    exact hh.symm.trans (congrArg (objective rate) hz)
  have hxT : ∀ u, Tangent (j x) (j u) := by
    intro u
    rw [hx]
    apply (maskTangent_iff y (j u)).mp
    rw [show tiedMask y = f.2 from congrArg Prod.snd hy]
    exact u.property
  have hGrad := gradient_on_actual_gate_face j (maskInclusion_metric f.2)
    rate f.1 x vo (by simpa only [hx] using hyC.1) hxT (by simpa only [hw, hx] using hc)
  have hp := hS x hD
  rw [hXF,hZF,hGrad,norm_neg,hNorm] at hp
  exact hp

/-- The exact finite tied-face model derives its local physical
gradient bound from the single usual analytic premise. -/
theorem relu_physical_local_slope_from_analytic_slope (rate : ℝ)
    (hKL : SmallFiniteDimensionalAnalyticSlope) :
    ReluPhysicalLocalSlope (I := I) (G := G) rate := by
  classical
  intro q _
  let F := {f : FaceIndex I G // compatibleFace f q}
  letI : Fintype F := Fintype.ofFinite F
  let δ (y : Params I G) := |objective rate y-objective rate q|
  let V (w : Params I G) := Real.sqrt (normSq w)
  let d (y : Params I G) := dist (parameterUnpack y) (parameterUnpack q)
  have hAll (S : Finset F) :
      ∃ r α C : ℝ, 0 < r ∧ 0 ≤ α ∧ α < 1 ∧ 0 < C ∧
        ∀ f ∈ S, ∀ y w : Params I G, physicalIndex y = f.1 →
          d y ≤ r → δ y ≤ 1 → Tangent y w →
          -euclideanCovector w ∈ clarke rate y → (δ y)^α ≤ C*V w := by
    induction S using Finset.induction_on with
    | empty => exact ⟨1,1/2,1,one_pos,by norm_num,by norm_num,one_pos,by simp⟩
    | @insert f S hf ih =>
      obtain ⟨r,α,C,hr,hα,hα',hC,hS⟩ := ih
      obtain ⟨s,β,D,hs,hβ,hβ',hD,hF⟩ :=
        actual_face_slope_at_compatible_center rate q f.1 f.2 hKL
      refine ⟨min r s,max α β,max C D,lt_min hr hs,hα.trans (le_max_left _ _),max_lt hα' hβ',
        hC.trans_le (le_max_left _ _),?_⟩
      intro j hj y w hY hNear hSmall hT hCl
      have hnon : 0 ≤ δ y := abs_nonneg _
      have hv : 0 ≤ V w := Real.sqrt_nonneg _
      rcases Finset.mem_insert.mp hj with h|hj
      · subst j
        exact (Real.rpow_le_rpow_of_exponent_ge' hnon hSmall hβ (le_max_right _ _)).trans <|
          (hF y w hY (hNear.trans (min_le_right _ _)) hT hCl).trans
            (mul_le_mul_of_nonneg_right (le_max_right _ _) hv)
      · exact (Real.rpow_le_rpow_of_exponent_ge' hnon hSmall hα (le_max_left _ _)).trans <|
          (hS j hj y w hY (hNear.trans (min_le_left _ _)) hSmall hT hCl).trans
            (mul_le_mul_of_nonneg_right (le_max_left _ _) hv)
  obtain ⟨r,α,C,hr,hα,hα',hC,hSlope⟩ := hAll Finset.univ
  have hD₀ : Tendsto δ (𝓝 q) (𝓝 0) := by
    simpa [δ] using (((continuous_objective (I := I) (G := G) rate).tendsto q).sub_const (objective rate q)).abs
  have hB : Tendsto (parameterEquiv : ParameterSpace I G → Params I G) (𝓝 (parameterUnpack q)) (𝓝 q) := by
    simpa only [show parameterEquiv (parameterUnpack q) = q from
      ContinuousLinearEquiv.apply_symm_apply parameterEquiv q] using
        (parameterEquiv.continuous.continuousAt (x:=parameterUnpack q)).tendsto
  obtain ⟨b,hb,hNear⟩ := Metric.eventually_nhds_iff.mp (hB.eventually
    ((eventually_actual_face_compatible_center q).and (hD₀.eventually_lt_const zero_lt_one)))
  refine ⟨min r (b/2),lt_min hr (half_pos hb),α,hα,hα',C,hC,?_⟩
  intro y w hy hyT hyC
  have hClose : d y < b := (hy.trans (min_le_right _ _)).trans_lt (half_lt_self hb)
  have hG := hNear hClose
  rw [show parameterEquiv (parameterUnpack y) = y from ContinuousLinearEquiv.apply_symm_apply parameterEquiv y] at hG
  let f : F := ⟨physicalIndex y,hG.1⟩
  exact hSlope f (Finset.mem_univ f) y w rfl (hy.trans (min_le_left _ _)) hG.2.le hyT hyC

theorem relu_parameter_limit_of_analytic_slope (rate T : ℝ)
    (hRate : 0 < rate) (hKL : SmallFiniteDimensionalAnalyticSlope)
    (p v : ℝ → Params I G) (hp : ContinuousOn p (Ici T))
    (hvel : ∀ᵐ t : ℝ, T < t → HasDerivAt p (v t) t)
    (hcl : ∀ᵐ t : ℝ, T < t → -euclideanCovector (v t) ∈ clarke rate (p t))
    (hFTC : ∀ a b : ℝ, T ≤ a → a ≤ b → (∫ t in a..b, v t) = p b-p a) :
    ∃ q : Params I G, Tendsto p atTop (𝓝 q) :=
  relu_parameter_limit_of_physical_local_slope rate T hRate
    (relu_physical_local_slope_from_analytic_slope rate hKL) p v hp hvel hcl hFTC

#print axioms relu_parameter_limit_of_analytic_slope
#print axioms eventually_actual_face_compatible_center
#print axioms actual_face_slope_at_compatible_center
end
end MAIS.O5ReluAnalyticSlope
