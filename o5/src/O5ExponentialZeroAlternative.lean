module

public import O5ExponentialModeCompact

@[expose] public section

/-! Exact zero persistence in a finite relative-error linear flow. This
completes the generic trajectory alternative without excluding paths
which hit zero on the tail. -/
open Filter MeasureTheory Set InnerProductSpace
open scoped Topology Interval NNReal
namespace MAIS.O5ExponentialAngular
noncomputable section
variable {E F : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype F]
  [FiniteDimensional ℝ E] [CompleteSpace E]

omit [InnerProductSpace ℝ E] [FiniteDimensional ℝ E] [CompleteSpace E] in
private theorem normSq_lipschitz_on_Icc {u : ℝ → E} {a c : ℝ} {C : ℝ≥0}
    (hac : a ≤ c) (h : LipschitzOnWith C u (Icc a c)) :
    ∃ L : ℝ≥0, LipschitzOnWith L (fun t => ‖u t‖^2) (Icc a c) := by
  let B := ‖u a‖ + C*(c-a)
  have hB : 0 ≤ B := add_nonneg (norm_nonneg _) (mul_nonneg C.coe_nonneg (sub_nonneg.mpr hac))
  have hNorm (t : ℝ) (ht : t ∈ Icc a c) : ‖u t‖ ≤ B := by
    have hb := h.dist_le_mul t ht a (left_mem_Icc.mpr hac)
    rw [dist_eq_norm,Real.dist_eq,abs_of_nonneg (sub_nonneg.mpr ht.1)] at hb
    calc
      _ = ‖(u t-u a)+u a‖ := by rw [sub_add_cancel]
      _ ≤ ‖u t-u a‖+‖u a‖ := norm_add_le _ _
      _ ≤ B := by
        have hC := mul_le_mul_of_nonneg_left (sub_le_sub_right ht.2 a) C.coe_nonneg
        dsimp [B]
        linarith only [hb,hC]
  refine ⟨⟨2*B*C,by positivity⟩, LipschitzOnWith.of_dist_le_mul ?_⟩
  intro x hx y hy
  have hX := hNorm x hx
  have hY := hNorm y hy
  have hN := abs_norm_sub_norm_le (u x) (u y)
  have hS : ‖u x‖+‖u y‖ ≤ 2*B := by linarith only [hX,hY]
  rw [Real.dist_eq,show ‖u x‖^2-‖u y‖^2 = (‖u x‖-‖u y‖)*(‖u x‖+‖u y‖) by ring,abs_mul,
    abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  have hD := h.dist_le_mul x hx y hy
  rw [dist_eq_norm] at hD
  have hh := mul_le_mul (hN.trans hD) hS (add_nonneg (norm_nonneg _) (norm_nonneg _))
    (mul_nonneg C.coe_nonneg dist_nonneg)
  exact hh.trans_eq (by change (C:ℝ)*dist x y*(2*B) = (2*B*C)*dist x y; ring)

omit [FiniteDimensional ℝ E] [CompleteSpace E] in
theorem relative_linear_zero_persists (A : F → E →L[ℝ] E) (face : ℝ → F)
    (u e : ℝ → E) {T b K t₀ : ℝ} (hT : T ≤ t₀)
    (hb : 0 < b) (hK : 0 ≤ K)
    (hU : ∀ c ≥ T, ∃ L : ℝ≥0, LipschitzOnWith L u (Icc T c))
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖)
    (h0 : u t₀ = 0) : ∀ t ≥ t₀, u t = 0 := by
  classical
  let J := ∑ i : F, ‖A i‖
  let C := J+K*Real.exp (-b*T)
  let w := fun t => ‖u t‖^2
  let wd := fun t => 2*inner ℝ (u t) (A (face t) (u t)+e t)
  have hL : LocallyLipschitzOn (Ici T) w := locallyLipschitz_tail_from_compact (fun c h => by
    obtain ⟨L,hL⟩ := hU c h
    exact normSq_lipschitz_on_Icc h hL)
  have hd : ∀ᵐ t : ℝ, T < t → HasDerivAt w (wd t) t ∧ wd t ≤ -(-2*C)*w t := by
    filter_upwards [hder] with t hh ht
    have hA : ‖A (face t)‖ ≤ J := Finset.single_le_sum (f := fun i => ‖A i‖)
      (fun _ _ => norm_nonneg _) (Finset.mem_univ _)
    have hKexp : K*Real.exp (-b*t) ≤ K*Real.exp (-b*T) :=
      mul_le_mul_of_nonneg_left (Real.exp_le_exp.mpr
        (mul_le_mul_of_nonpos_left ht.le (neg_nonpos.mpr hb.le))) hK
    have hV : ‖A (face t) (u t)+e t‖ ≤ C*‖u t‖ := by
      refine (norm_add_le _ _).trans ((add_le_add ((A _).le_opNorm _) (hh ht).2).trans ?_)
      dsimp [C]
      rw [add_mul]
      exact add_le_add (mul_le_mul_of_nonneg_right hA (norm_nonneg _))
        (mul_le_mul_of_nonneg_right hKexp (norm_nonneg _))
    have hc := (le_abs_self _).trans (abs_real_inner_le_norm (u t) (A (face t) (u t)+e t))
    refine ⟨(hh ht).1.norm_sq,?_⟩
    dsimp [wd,w]
    nlinarith only [hc,mul_le_mul_of_nonneg_left hV (norm_nonneg (u t))]
  intro t ht
  have ht' := MAIS.SelectionExponentialEnvelope.exponential_envelope hT ht hL hd
  rw [show w t₀ = 0 by simp [w,h0],zero_mul] at ht'
  have hn : ‖u t‖ = 0 := by
    change ‖u t‖^2 ≤ 0 at ht'
    by_contra hnz
    exact (not_lt_of_ge ht') (sq_pos_of_ne_zero hnz)
  exact norm_eq_zero.mp hn

theorem finite_face_zero_or_exponential_mode (A : F → E →L[ℝ] E)
    (hA : ∀ i, (A i).toLinearMap.IsSymmetric)
    (face : ℝ → F) (u e : ℝ → E) (energy : ℝ → ℝ) (T b K : ℝ)
    (hb : 0 < b) (hK : 0 ≤ K)
    (hU : ∀ a c, T ≤ a → a ≤ c → ∃ C : ℝ≥0, LipschitzOnWith C u (Icc a c))
    (hE : ContinuousOn energy (Ici T))
    (hsel : ∀ t ≥ T, energy t = ray (A (face t)) (unit (u t))/2)
    (hder : ∀ᵐ t : ℝ, T < t →
        HasDerivAt u (A (face t) (u t)+e t) t ∧ ‖e t‖ ≤ K*Real.exp (-b*t)*‖u t‖) :
    (∀ᶠ t in atTop, u t = 0) ∨
      ∃ dStar : ℝ, ∃ w : E, w ≠ 0 ∧
        Tendsto (fun t => Real.exp (-dStar*t) • u t) atTop (𝓝 w) := by
  by_cases h : ∀ t ≥ T, u t ≠ 0
  · exact Or.inr (finite_face_exponential_mode_of_compact_lipschitz A hA face u e energy T b K
      hb hK h hU hE hsel hder)
  · push_neg at h
    obtain ⟨t,ht,hzero⟩ := h
    exact Or.inl ((eventually_ge_atTop t).mono (fun s hs =>
      relative_linear_zero_persists A face u e ht hb hK (fun c hc => hU T c le_rfl hc)
        hder hzero s hs))

#print axioms finite_face_zero_or_exponential_mode
end
end MAIS.O5ExponentialAngular
