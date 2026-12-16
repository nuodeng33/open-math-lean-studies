import MAISDecayNear

/-! Scale invariance and continuity on the nonzero spectral domain. -/
namespace MAIS.Decay
noncomputable section
open Set Filter Topology

variable {G ι : Type*} [Group G] [Fintype G] [Fintype ι]

open private MAIS.Decay.center_scale from MAISDecayObjective

omit [Group G] in
theorem centered_scale (x : Weights ι G) {s : ℝ} (hs : 0 ≤ s) (a b c : G) :
    centered (s • x) a b c = s^2 * centered x a b c := by
  have he : networkLogits (s • x).1 (s • x).2.1 (s • x).2.2 a b =
      fun d => s^2 * networkLogits x.1 x.2.1 x.2.2 a b d :=
    funext fun d => networkLogits_scale _ _ _ hs a b d
  unfold centered
  rw [he,MAIS.Decay.center_scale]

omit [Group G] in
theorem tensorNorm_scale (x : Weights ι G) {s : ℝ} (hs : 0 ≤ s) :
    tensorNorm (s • x) = s^2 * tensorNorm x := by
  unfold tensorNorm tableMean mean
  simp only [centered_scale x hs,mul_pow,← Finset.mul_sum, mul_div_assoc]
  rw [Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (sq_nonneg _)]

theorem characterBeta_scale (x : Weights ι G) {s : ℝ} (hs : 0 < s) (φ : G → ℂ) :
    characterBeta (s • x) φ = characterBeta x φ := by
  have hn : ((s^2:ℝ) : ℂ) ≠ 0 := by exact_mod_cast pow_ne_zero 2 hs.ne'
  unfold characterBeta
  simp only [centered_scale x hs.le,tensorNorm_scale x hs.le,Complex.ofReal_mul,mul_assoc,
    ← Finset.mul_sum]
  rw [mul_left_comm ((Fintype.card G : ℂ)^3), mul_div_mul_left _ _ hn]

def classWeight (x : Weights ι G) (C : Finset (G → ℂ)) :=
  Real.sqrt (∑ φ ∈ C, ‖characterBeta x φ‖ ^ 2)

theorem keySet_scale (x : Weights ι G) {s : ℝ} (hs : 0 < s)
    (A : Set (Finset (G → ℂ))) (ε : ℝ) : keySet A ε (s • x) = keySet A ε x := by
  ext C
  simp only [keySet,characterBeta_scale x hs]

omit [Group G] in
theorem tensorNorm_continuous : Continuous (tensorNorm (ι:=ι) (G:=G)) := by
  unfold tensorNorm tableMean mean centered center mean networkLogits
  fun_prop

theorem classWeight_continuousAt {x : Weights ι G} (hx : 0 < tensorNorm x)
    (C : Finset (G → ℂ)) : ContinuousAt (fun z => classWeight z C) x := by
  have h (φ : G → ℂ) : ContinuousAt (fun z => characterBeta z φ) x := by
    unfold characterBeta
    apply ContinuousAt.div
    · unfold centered center mean networkLogits;fun_prop
    · have ht : ContinuousAt (tensorNorm (ι:=ι) (G:=G)) x := tensorNorm_continuous.continuousAt
      fun_prop
    · exact mul_ne_zero (pow_ne_zero _ (Nat.cast_ne_zero.mpr Fintype.card_ne_zero))
        (Complex.ofReal_ne_zero.mpr hx.ne')
  unfold classWeight
  fun_prop

theorem keySet_singleton_near {x : Weights ι G} (hx : 0 < tensorNorm x)
    {A : Set (Finset (G → ℂ))} (ha : A.Finite) {C : Finset (G → ℂ)} (hc : C ∈ A)
    {ε : ℝ} (hs : ε < classWeight x C)
    (ho : ∀ D ∈ A, D ≠ C → classWeight x D < ε) :
    ∀ᶠ z in 𝓝 x, keySet A ε z = {C} := by
  have hh : ∀ᶠ z in 𝓝 x, ∀ D ∈ A, D ≠ C → classWeight z D < ε := by
    apply ha.eventually_all.mpr
    intro D hd
    by_cases he : D = C
    · exact Eventually.of_forall fun _ hn => (hn he).elim
    · exact ((classWeight_continuousAt hx D).eventually (gt_mem_nhds (ho D hd he))).mono
        fun _ h _ => h
  filter_upwards [hh,(classWeight_continuousAt hx C).eventually (lt_mem_nhds hs)] with z hz hzc
  ext D
  change D ∈ A ∧ ε ≤ classWeight z D ↔ D = C
  exact ⟨fun h => Classical.byContradiction fun hn => h.2.not_gt (hz D h.1 hn),
    fun he => he.symm ▸ ⟨hc,(show ε < classWeight z C from hzc).le⟩⟩

#print axioms keySet_scale
#print axioms keySet_singleton_near
end
end MAIS.Decay
