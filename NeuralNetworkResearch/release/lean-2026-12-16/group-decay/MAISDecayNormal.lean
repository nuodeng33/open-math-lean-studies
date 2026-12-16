import MAISDecayWalls

/-! A finite-dimensional chart criterion for the physical, counting
inner-product slope. Face witnesses need only bound one directional
derivative, uniformly over the compatible masks. -/
namespace MAIS.Decay
noncomputable section
open Filter Topology Set
variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

open private MAIS.Decay.pairing from MAISDecayQuotient

private def riesz : Weights ι G →L[ℝ] (Weights ι G →L[ℝ] ℝ) :=
  LinearMap.toContinuousLinearMap {
    toFun := MAIS.Decay.pairing
    map_add' := by
      intro w z
      apply ContinuousLinearMap.ext; intro x
      change parameterPair x (w+z) = parameterPair x w + parameterPair x z
      simp only [parameterPair,Prod.fst_add,Prod.snd_add,Pi.add_apply,mul_add,Finset.sum_add_distrib]
      ring
    map_smul' := by
      intro s z
      apply ContinuousLinearMap.ext; intro x
      change parameterPair x (s • z) = s * parameterPair x z
      simp only [parameterPair,Prod.smul_fst,Prod.smul_snd,Pi.smul_apply,smul_eq_mul,
        mul_left_comm _ s, ← Finset.mul_sum, ← mul_add] }

omit [Group G] in
private theorem riesz_bound {p : Weights ι G →L[ℝ] ℝ} {w : Weights ι G}
    (h : ∀ u, p u = -parameterPair w u) :
    ‖p‖ ≤ (‖riesz (ι:=ι) (G:=G)‖+1) * Real.sqrt (sizeSq w) := by
  have hp : p = -riesz w := by
    apply ContinuousLinearMap.ext; intro u
    change p u = -parameterPair u w
    rw [h]
    simp only [parameterPair,mul_comm]
  rw [hp,norm_neg]
  exact (riesz.le_opNorm w).trans (mul_le_mul (le_add_of_nonneg_right zero_le_one)
    (norm_le_radius _) (norm_nonneg _) (by positivity))

def FaceAt (r K : ℝ) (y z : Weights ι G) : Prop :=
  energy r y ≤ energy r z ∧
  (energy r z = energy r y → networkLogits z.1 z.2.1 z.2.2 = networkLogits y.1 y.2.1 y.2.2) ∧
  ∃ v : Weights ι G, ‖v‖ ≤ K * Real.sqrt (energy r z - energy r y) ∧
    ∀ m, z ∈ wallSet m → energy r z - energy r y ≤ fderiv ℝ (chartEnergy r m) z v

theorem FaceAt.slope {y z : Weights ι G} {r K : ℝ} (h : FaceAt r K y z) (hK : 0 < K)
    {p : Weights ι G →L[ℝ] ℝ} (hp : p ∈ clarkeHull (energy r) z) :
    Real.sqrt (energy r z - energy r y) ≤ K * ‖p‖ := by
  obtain ⟨hle, _, v, hv, hm⟩ := h
  have hh : energy r z - energy r y ≤ ‖p‖ * ‖v‖ := ((closed_charts r).clarke hm hp).trans ((le_abs_self _).trans
    (by rw [← Real.norm_eq_abs]; exact p.le_opNorm v))
  have ht := hh.trans (mul_le_mul_of_nonneg_left hv (norm_nonneg p))
  by_cases h : energy r y < energy r z
  · apply le_of_mul_le_mul_right _ (Real.sqrt_pos.2 (sub_pos.2 h))
    rw [← sq,Real.sq_sqrt (sub_nonneg.mpr hle),mul_assoc, mul_left_comm K]
    exact ht
  · rw [le_antisymm hle (not_lt.mp h),sub_self,Real.sqrt_zero]
    exact mul_nonneg hK.le (norm_nonneg _)

theorem Sharp.local {r δ K : ℝ} {y : Weights ι G} (h : Sharp r δ y) (hδ : 0 < δ)
    (hK : 0 < K) (hf : ∀ᶠ z in 𝓝 y, mixedMap y z = 0 → FaceAt r K y z) :
    ∃ k > 0, ∃ R > 0, SlopeBall r k R y ∧
      ∀ z ∈ Metric.ball y R, energy r z = energy r y →
        networkLogits z.1 z.2.1 z.2.2 = networkLogits y.1 y.2.1 y.2.2 := by
  obtain ⟨P,hPy,hP,η,hη,hz⟩ := h.normal hδ
  have hpt : Tendsto P (𝓝 y) (𝓝 y) := by simpa only [hPy] using P.continuous.tendsto y
  have he : ∀ᶠ z in 𝓝 y, energy r z - energy r y < 1 :=
    ((((energy_charts r).cont.tendsto y).sub_const _).eventually
      (gt_mem_nhds (show energy r y - energy r y < 1 by simp)))
  obtain ⟨R,hR,hb⟩ := Metric.eventually_nhds_iff.mp
    (hz.and (hf.and ((hpt.eventually hf).and he)))
  let c := ‖riesz (ι:=ι) (G:=G)‖+1
  let k := min K⁻¹ η / c
  have hc : 0 < c := by unfold c; positivity
  have hk : 0 < k := div_pos (lt_min (by positivity) hη) hc
  have H (z : Weights ι G) (hz' : z ∈ Metric.ball y R) :
      energy r y ≤ energy r z ∧ (energy r z = energy r y →
        networkLogits z.1 z.2.1 z.2.2 = networkLogits y.1 y.2.1 y.2.2) ∧
      ∀ p ∈ clarkeHull (energy r) z,
        min K⁻¹ η * Real.sqrt (energy r z - energy r y) ≤ ‖p‖ := by
    obtain ⟨hn,ht,hp,he'⟩ := hb hz'
    by_cases h0 : mixedMap y z = 0
    · refine ⟨(ht h0).1,(ht h0).2.1,fun p hpc => ?_⟩
      apply (mul_le_mul_of_nonneg_right (min_le_left _ _) (Real.sqrt_nonneg _)).trans
      rw [inv_mul_le_iff₀ hK]; exact (ht h0).slope hK hpc
    · have hgt := (hp (hP z)).1.trans_lt (hn h0).1
      refine ⟨hgt.le,fun heq => (hgt.ne' heq).elim,fun p hpc => ?_⟩
      apply le_trans _ ((hn h0).2 p hpc)
      have hroot : Real.sqrt (energy r z - energy r y) ≤ 1 := by
        simpa using Real.sqrt_le_sqrt he'.le
      exact (mul_le_mul (min_le_right _ _) hroot (Real.sqrt_nonneg _) hη.le).trans_eq (mul_one _)
  refine ⟨k,hk,R,hR,fun z hz' => ⟨(H z hz').1,?_⟩, fun z hz' => (H z hz').2.1⟩
  rintro w ⟨p,hp,hw⟩
  have ht := ((H z hz').2.2 p hp).trans (riesz_bound hw)
  have hroot : k * Real.sqrt (energy r z - energy r y) ≤ Real.sqrt (sizeSq w) := by
    unfold k
    rw [div_mul_eq_mul_div,div_le_iff₀ hc,mul_comm _ c]
    exact ht
  have hm := pow_le_pow_left₀ (mul_nonneg hk.le (Real.sqrt_nonneg _)) hroot 2
  rwa [mul_pow,Real.sq_sqrt (sizeSq_nonneg w),Real.sq_sqrt (sub_nonneg.mpr (H z hz').1)] at hm

#print axioms FaceAt.slope
#print axioms Sharp.local
end
end MAIS.Decay
