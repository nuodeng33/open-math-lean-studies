import FuseReach

namespace ExactEdges
open JointSlope Finset
noncomputable section

variable {I : Type*} [Fintype I] {E : I → I → Prop} {w s t d : I → ℝ}
variable [Nonempty I] {q : ℝ}

theorem weighted_gap (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : stable E (fun i => w i*s i)) (hq : 0 ≤ q) (hp : constrained E s t q) :
    (∑ i, w i*(s i*t i)) ≤ q ∧
      (q ≤ ∑ i, w i*(s i*t i) → ∃ c : ℝ, ∀ i, s i * (t i-c) = q) := by
  obtain ⟨u,hu,hv⟩ := bound_lift (safe_path hp hq)
  let R (i : I) := w i * s i * u i - w i*(s i*t i-q)
  have he (i : I) : 0 ≤ R i := by
    have ha : s i*t i-q ≤ s i*u i := by
      by_cases h : s i = 0
      · simp [h,hq]
      have h0 := hv i
      unfold potential at h0
      rwa [mul_div_cancel₀ _ h] at h0
    unfold R
    rw [mul_assoc]
    exact sub_nonneg.mpr (mul_le_mul_of_nonneg_left ha (hw i).le)
  have hs : (∑ i, R i) =
      (∑ i, w i*s i*u i) - ((∑ i, w i*(s i*t i))-q) := by
    unfold R
    simp only [mul_sub,sum_sub_distrib,←sum_mul,h1,one_mul]
  have hn : 0 ≤ ∑ i, R i := sum_nonneg fun i _ => he i
  have hb := nonpos hm hu
  refine ⟨by linarith,fun ht => ?_⟩
  have h0 : (∑ i, R i) = 0 := by linarith

  have hc : 0 ≤ ∑ i, w i*s i*u i := by linarith
  refine ⟨u (Classical.arbitrary I),fun i => ?_⟩
  have hq' := (sum_eq_zero_iff_of_nonneg (fun j _ => he j)).mp h0 i (mem_univ _)
  have hrig := rigid hm hu hc i (Classical.arbitrary I)
  unfold R at hq'
  rw [sub_eq_zero,mul_assoc] at hq'
  have h2 := mul_left_cancel₀ (hw i).ne' hq'
  rw [←hrig]
  linarith

theorem path_equal (hw : ∀ i, 0 < w i) (h1 : ∑ i, w i = 1)
    (hm : stable E (fun i => w i*s i)) (hq : 0 ≤ q) (hp : constrained E s t q)
    (ht : q ≤ ∑ i, w i*(s i*t i)) {i j : I} (he : across E s i j) :
    (s i-s j)*(t i-t j) = 4*q ∧ (0 < q → s i+s j = 0) := by
  obtain ⟨c,hc⟩ := (weighted_gap hw h1 hm hq hp).2 ht
  have hm' := mul_pos he.1 (neg_pos.mpr he.2.1)
  have eq : (s i * (-s j))*((s i-s j)*(t i-t j)-4*q) = q*(s i+s j)^2 := by
    linear_combination -(s j*(s i-s j)) * hc i + (s i*(s i-s j)) * hc j
  have hl : (s i-s j)*(t i-t j) = 4*q := by
    apply le_antisymm (hp _ _ he)
    apply sub_nonneg.mp
    apply nonneg_of_mul_nonneg_right _ hm'
    rw [eq]
    exact mul_nonneg hq (sq_nonneg _)
  rw [hl,sub_self,mul_zero,eq_comm] at eq
  exact ⟨hl,fun h => sq_eq_zero_iff.mp ((mul_eq_zero.mp eq).resolve_left h.ne')⟩

end
end ExactEdges
