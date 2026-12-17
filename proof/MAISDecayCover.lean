module

public import MAISDecayTable

@[expose] public section

/-! Closed masks: unlike equality of chart values alone, membership
retains the actual signs at every nonzero gate, even in the Clarke hull. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {W I : Type*} [NormedAddCommGroup W] [NormedSpace ℝ W] [Finite I]

structure ClosedCover (f : W → ℝ) (F : I → W → ℝ) (C : I → Set W) : Prop where
  smooth : ∀ i, ContDiff ℝ 1 (F i)
  closed : ∀ i, IsClosed (C i)
  agree : ∀ i z, z ∈ C i → f z = F i z
  cover : ∀ z, ∃ i, z ∈ C i

variable {f : W → ℝ} {F : I → W → ℝ} {C : I → Set W}

theorem ClosedCover.direction (hf : ClosedCover f F C) {z : W} {p : W →L[ℝ] ℝ}
    (hp : HasFDerivAt f p z) (v : W) :
    ∃ i, z ∈ C i ∧ p v = fderiv ℝ (F i) z v := by
  let w := fun t : ℝ => z + t • v
  have hw : HasDerivAt w v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add z)
  have hw0 : w 0 = z := by simp [w]
  have hi : ∃ i, ∃ᶠ t in 𝓝[≠] (0:ℝ), w t ∈ C i := by
    by_contra! h
    have ha : ∀ᶠ t in 𝓝[≠] (0:ℝ), ∀ i, w t ∉ C i :=
      eventually_all.mpr fun i => h i
    obtain ⟨t,ht⟩ := ha.exists
    exact (hf.cover (w t)).elim fun i he => ht i he
  obtain ⟨i,hi⟩ := hi
  have hm : w 0 ∈ C i := (hf.closed i).mem_of_frequently_of_tendsto hi hw.continuousAt.continuousWithinAt
  have he : (f ∘ w) 0 = (F i ∘ w) 0 := hf.agree i _ hm
  rw [← hw0] at hp ⊢
  refine ⟨i, hm, ?_⟩
  have A := hp.comp_hasDerivAt _ hw
  have B := (((hf.smooth i).differentiable one_ne_zero) (w 0)).hasFDerivAt.comp_hasDerivAt _ hw
  apply tendsto_nhds_unique_of_frequently_eq (hasDerivAt_iff_tendsto_slope.mp A)
    (hasDerivAt_iff_tendsto_slope.mp B)
  exact hi.mono fun t ht => by simp only [slope,he,Function.comp_apply,hf.agree i _ ht]

theorem ClosedCover.clarke (hf : ClosedCover f F C) {z v : W} {a : ℝ}
    (ha : ∀ i, z ∈ C i → a ≤ fderiv ℝ (F i) z v)
    {p : W →L[ℝ] ℝ} (hp : p ∈ clarkeHull f z) : a ≤ p v := by
  let G (i : I) := {y : W × (W →L[ℝ] ℝ) | y.1 ∈ C i ∧
    y.2 v = fderiv ℝ (F i) y.1 v}
  have hc (i : I) : IsClosed (G i) :=
    ((hf.closed i).preimage continuous_fst).inter
      (isClosed_eq (continuous_snd.clm_apply continuous_const)
      ((((hf.smooth i).continuous_fderiv one_ne_zero).comp continuous_fst).clm_apply continuous_const))
  have hg : closure {y : W × (W →L[ℝ] ℝ) | HasFDerivAt f y.2 y.1} ⊆ ⋃ i, G i :=
    closure_minimal (fun _ hy => mem_iUnion.mpr (hf.direction hy v)) (isClosed_iUnion_of_finite hc)
  have hh : clarkeHull f z ⊆ {q : W →L[ℝ] ℝ | a ≤ q v} := by
    apply closure_minimal _ (isClosed_le continuous_const (continuous_id.clm_apply continuous_const))
    apply convexHull_min _ (convex_halfSpace_ge (ContinuousLinearMap.apply ℝ ℝ v).isLinear a)
    intro q hq
    obtain ⟨i,hi⟩ := mem_iUnion.mp (hg (show (z,q) ∈ _ from hq))
    exact (ha i hi.1).trans_eq hi.2.symm
  exact hh hp



theorem ClosedCover.shrink (hf : ClosedCover f F C) (y : W) :
    ∀ᶠ z in 𝓝 y, ∀ i, z ∈ C i → y ∈ C i := by
  apply eventually_all.mpr
  intro i
  by_cases h : y ∈ C i
  · exact Eventually.of_forall (fun _ _ => h)
  filter_upwards [(hf.closed i).isOpen_compl.mem_nhds h] with z hz hp
  exact (hz hp).elim

/-- An oblique projection onto the zero-gate face suffices. The
construction inverts the map only on its actual range; there need
not be a linearly independent family of mixed gates. -/
theorem face_retraction {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    [FiniteDimensional ℝ Y] (L : W →L[ℝ] Y) :
    ∃ P : W →L[ℝ] W, ∃ K > (0:ℝ), (∀ z, L (P z) = 0) ∧
      (∀ z, L z = 0 → P z = z) ∧ ∀ z, ‖z - P z‖ ≤ K * ‖L z‖ := by
  obtain ⟨B,hB⟩ := L.rangeRestrict.exists_rightInverse_of_surjective
    (LinearMap.range_rangeRestrict L.toLinearMap)
  let P := ContinuousLinearMap.id ℝ W - B.comp L.rangeRestrict
  refine ⟨P,‖B‖+1,by positivity,?_,?_,?_⟩
  · intro z
    change L (z-B (L.rangeRestrict z)) = 0
    rw [map_sub,sub_eq_zero]
    exact (congrArg Subtype.val (DFunLike.congr_fun hB (L.rangeRestrict z))).symm
  · intro z hz
    have h : L.rangeRestrict z = 0 := Subtype.ext hz
    change z-B (L.rangeRestrict z) = z
    rw [h,map_zero,sub_zero]
  · intro z
    change ‖z-(z-B (L.rangeRestrict z))‖ ≤ _
    rw [sub_sub_cancel]
    exact (B.le_opNorm _).trans (mul_le_mul_of_nonneg_right
      (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- Both the normal slope and the strict off-face energy drop follow
from the same finite branch inequalities at the single center. -/
theorem ClosedCover.normal (hf : ClosedCover f F C)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] [FiniteDimensional ℝ Y]
    (L : W →L[ℝ] Y) {y : W} (hy : L y = 0)
    (hface : ∀ᶠ z in 𝓝 y, L z = 0 → ∀ i, y ∈ C i → z ∈ C i)
    {δ : ℝ} (hδ : 0 < δ)
    (hsharp : ∀ᶠ z in 𝓝 y, ∀ i, z ∈ C i →
      ∀ v, L v = L z → δ*‖L z‖ ≤ fderiv ℝ (F i) y v) :
    ∃ P : W →L[ℝ] W, P y = y ∧ (∀ z, L (P z) = 0) ∧
      ∃ η > (0:ℝ), ∀ᶠ z in 𝓝 y, L z ≠ 0 →
        f (P z) < f z ∧ ∀ p ∈ clarkeHull f z, η ≤ ‖p‖ := by
  obtain ⟨P,K,hK,hP,hfix,hd⟩ := face_retraction L
  have hPy := hfix y hy
  have hpt : Tendsto P (𝓝 y) (𝓝 y) := by simpa only [hPy] using P.continuous.tendsto y
  let η := δ/K/2
  have hη : 0 < η := by unfold η; positivity
  have hE : ∀ᶠ z in 𝓝 y, ∀ i,
      ‖F i z - F i (P z) - fderiv ℝ (F i) y (z - P z)‖ ≤ η * ‖z-P z‖ := by
    refine eventually_all.mpr fun i => ?_
    have hh := ((hf.smooth i).contDiffAt.hasStrictFDerivAt (x:=y) (((hf.smooth i).differentiable one_ne_zero) y).hasFDerivAt one_ne_zero).isLittleO.def hη
    exact (tendsto_id.prodMk_nhds hpt).eventually hh
  have hD : ∀ᶠ z in 𝓝 y, ∀ i, ‖fderiv ℝ (F i) z - fderiv ℝ (F i) y‖ < η := by
    refine eventually_all.mpr fun i => ?_
    exact (((hf.smooth i).continuous_fderiv one_ne_zero).continuousAt.tendsto.eventually
      (Metric.ball_mem_nhds _ hη)).mono (fun _ h => by simpa [Metric.mem_ball,dist_eq_norm] using h)
  refine ⟨P,hPy,hP,η,hη,?_⟩
  filter_upwards [hf.shrink y,hD,hE,hpt.eventually hface,hsharp] with z hi hd' he hp hs hz
  let n := z-P z
  have hn : L n = L z := by simp [n,hP]
  have hn' : 0 < ‖n‖ := norm_pos_iff.mpr (fun he => hz (by rw [← hn,he,map_zero]))
  have hh (i) (hc : z ∈ C i) : 2 * η * ‖n‖ ≤ fderiv ℝ (F i) y n := by
    apply le_trans _ (hs i hc n hn)
    have hk := mul_le_mul_of_nonneg_left (hd z) (div_pos hδ hK).le
    rw [← mul_assoc,div_mul_cancel₀ _ hK.ne'] at hk
    change 2*(δ/K/2)*‖n‖ ≤ _
    linarith
  constructor
  · obtain ⟨i,hc⟩ := hf.cover z
    rw [hf.agree i _ (hp (hP z) i (hi i hc)),hf.agree i _ hc]
    have h := he i
    rw [Real.norm_eq_abs] at h
    change |F i z - F i (P z) - fderiv ℝ (F i) y n| ≤ η * ‖n‖ at h
    linarith only [(abs_le.mp h).1,hh i hc,mul_pos hη hn']
  · intro p hpc
    have hm : η*‖n‖ ≤ p n := by
      apply hf.clarke _ hpc
      intro i hc
      have hb := ((fderiv ℝ (F i) z - fderiv ℝ (F i) y).le_opNorm n).trans
        (mul_le_mul_of_nonneg_right (hd' i).le hn'.le)
      rw [ContinuousLinearMap.sub_apply,Real.norm_eq_abs] at hb
      linarith only [(abs_le.mp hb).1,hh i hc]
    apply le_of_mul_le_mul_right _ hn'
    exact hm.trans ((le_abs_self _).trans (by rw [← Real.norm_eq_abs]; exact p.le_opNorm n))

#print axioms ClosedCover.clarke
#print axioms ClosedCover.normal
end
end MAIS.Decay
