module

public import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus
public import Mathlib.Analysis.SpecialFunctions.ExpDeriv

@[expose] public section

/-! A direct all-time small-data estimate for the rescaled velocity
used in the quadratic-activation support argument of O5 §4. -/
open Filter Set MeasureTheory
open scoped Topology Interval
namespace MAIS.O5SmallFlow
noncomputable section
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

theorem exp_neg_tendsto {a : ℝ} (ha : 0 < a) :
    Tendsto (fun t : ℝ => Real.exp (-a*t)) atTop (𝓝 0) := by
  exact Real.tendsto_exp_atBot.comp ((tendsto_const_mul_atBot_of_neg (neg_neg_of_pos ha)).2 tendsto_id)

theorem exp_le_one {a t : ℝ} (ha : 0 ≤ a) (ht : 0 ≤ t) :
    Real.exp (-a*t) ≤ 1 := Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr ha) ht)

private theorem interval_exp {a B l u : ℝ} (ha : 0 < a) :
    (∫ t in l..u, B * Real.exp (-a*t)) =
      B / a * (Real.exp (-a*l) - Real.exp (-a*u)) := by
  let Q := fun t : ℝ => -(B/a) * Real.exp (-a*t)
  have hD (t : ℝ) : HasDerivAt Q (B * Real.exp (-a*t)) t := by
    have h := ((Real.hasDerivAt_exp (-a*t)).comp t
      ((hasDerivAt_id t).const_mul (-a))).const_mul (-(B/a))
    convert h using 1
    · funext y
      rfl
    · field_simp
      <;> ring
  have hc : Continuous (fun t : ℝ => B * Real.exp (-a*t)) := by fun_prop
  rw [intervalIntegral.integral_eq_sub_of_hasDerivAt (fun t _ => hD t) (hc.intervalIntegrable l u)]
  dsimp [Q]
  ring

private theorem difference_bound {Y V : ℝ → E} (hy : ContinuousOn Y (Ici 0))
    (hv : ContinuousOn V (Ici 0)) (hder : ∀ t > 0, HasDerivAt Y (V t) t)
    {a B l u : ℝ} (ha : 0 < a) (hl : 0 ≤ l) (hlu : l ≤ u)
    (hB : ∀ t ∈ Icc l u, ‖V t‖ ≤ B * Real.exp (-a*t)) :
    ‖Y u - Y l‖ ≤ B / a * (Real.exp (-a*l) - Real.exp (-a*u)) := by
  have hsubset : Icc l u ⊆ Ici (0 : ℝ) := fun t ht => hl.trans ht.1
  rw [← intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le hlu (hy.mono hsubset)
    (fun t ht => hder _ (hl.trans_lt ht.1))
    (ContinuousOn.intervalIntegrable (by rw [uIcc_of_le hlu]; exact hv.mono hsubset))]
  rw [← interval_exp ha]
  apply intervalIntegral.norm_integral_le_of_norm_le hlu
  · exact Eventually.of_forall fun t ht => hB t ⟨ht.1.le,ht.2⟩
  · exact (by fun_prop : Continuous (fun t : ℝ => B * Real.exp (-a*t))).intervalIntegrable l u

/-- No reciprocal-norm derivative at zero is required. A first-exit
argument gives the all-time estimate, including the zero initial state
as a subcase (r>0). The physical flow is supplied via the velocity
bound of its rescaled parameter path. -/
theorem small_profile {Y V : ℝ → E} {a K r : ℝ}
    (ha : 0 < a) (hK : 0 ≤ K) (hr : 0 < r) (hsmall : 4*K*r < a)
    (hy : ContinuousOn Y (Ici 0)) (hv : ContinuousOn V (Ici 0))
    (hder : ∀ t > 0, HasDerivAt Y (V t) t)
    (hi : ‖Y 0‖ ≤ r)
    (hbound : ∀ t, 0 ≤ t → ‖Y t‖ ≤ 2*r →
      ‖V t‖ ≤ K * ‖Y t‖^2 * Real.exp (-a*t)) :
    (∀ t, 0 ≤ t → ‖Y t‖ < 2*r) ∧
      ∃ Z : E, Tendsto Y atTop (𝓝 Z) ∧ ‖Z - Y 0‖ ≤ 4*K*r^2/a := by
  let B := 4*K*r^2
  have hB : 0 ≤ B := by dsimp [B]; positivity
  have hBr : B/a < r := by
    apply (div_lt_iff₀ ha).2
    dsimp [B]
    nlinarith only [mul_lt_mul_of_pos_right hsmall hr]
  have cb (t : ℝ) (ht : 0 ≤ t) (hyt : ‖Y t‖ ≤ 2*r) :
      ‖V t‖ ≤ B*Real.exp (-a*t) := by
    refine (hbound t ht hyt).trans ?_
    have hs : ‖Y t‖^2 ≤ (2*r)^2 := pow_le_pow_left₀ (norm_nonneg _) hyt 2
    have hc := mul_le_mul_of_nonneg_left hs hK
    refine mul_le_mul_of_nonneg_right (hc.trans_eq ?_) (Real.exp_pos _).le
    dsimp [B]
    ring
  have hstay (t : ℝ) (ht : 0 ≤ t) : ‖Y t‖ < 2*r := by
    by_contra! hbad
    let F := fun s : ℝ => ‖Y s‖
    have hc (u : ℝ) : ContinuousOn F (Icc 0 u) := hy.norm.mono (fun s hs => hs.1)
    let Q : Set ℝ := Icc 0 t ∩ F ⁻¹' {2*r}
    have hQ : IsCompact Q := by
      obtain ⟨u,hu,he⟩ := continuousOn_iff_isClosed.mp (hc t) {2*r} isClosed_singleton
      have h : Q = Icc 0 t ∩ u := by
        change Icc 0 t ∩ F ⁻¹' {2*r} = Icc 0 t ∩ u
        rw [inter_comm (Icc 0 t) _,he,inter_comm]
      rw [h]
      exact isCompact_Icc.inter_right hu
    have hcross (u : ℝ) (hu : 0 ≤ u) (hu' : 2*r ≤ ‖Y u‖) :
        ∃ s ∈ Icc (0:ℝ) u, F s = 2*r := by
      have hm : 2*r ∈ Icc (F 0) (F u) := ⟨by dsimp [F]; linarith,hu'⟩
      exact intermediate_value_Icc hu (hc u) hm
    obtain ⟨u,hu⟩ := hQ.exists_isLeast (hcross t ht hbad)
    have hu0 : 0 ≤ u := hu.1.1.1
    have huEq : ‖Y u‖ = 2*r := hu.1.2
    have hUb (s : ℝ) (hs : s ∈ Icc 0 u) : ‖Y s‖ ≤ 2*r := by
      by_contra! hsbad
      obtain ⟨v,hv,hvf⟩ := hcross s hs.1 hsbad.le
      have hvu : u ≤ v := hu.2 ⟨⟨hv.1,hv.2.trans (hs.2.trans hu.1.1.2)⟩,hvf⟩
      have hsu := hvu.trans hv.2
      have hYe : ‖Y s‖ = 2*r := by rw [← le_antisymm hsu hs.2,huEq]
      exact False.elim (hsbad.ne hYe.symm)
    have hd := difference_bound hy hv hder ha (le_refl (0:ℝ)) hu0
      (fun s hs => cb s hs.1 (hUb s hs))
    have hle : ‖Y u - Y 0‖ ≤ B/a := by
      refine hd.trans ?_
      rw [mul_zero,Real.exp_zero]
      calc
        B/a * (1-Real.exp (-a*u)) ≤ B/a * 1 :=
          mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hB ha.le)
        _ = _ := mul_one _
    have hh := norm_add_le (Y u - Y 0) (Y 0)
    rw [sub_add_cancel] at hh
    linarith
  refine ⟨hstay,?_⟩
  have hd {l u : ℝ} (hl : 0 ≤ l) (hlu : l ≤ u) :
      dist (Y u) (Y l) ≤ (B/a)*Real.exp (-a*l) := by
    rw [dist_eq_norm]
    refine (difference_bound hy hv hder ha hl hlu
      (fun t ht => cb t (hl.trans ht.1) (hstay t (hl.trans ht.1)).le)).trans ?_
    exact mul_le_mul_of_nonneg_left (sub_le_self _ (Real.exp_pos _).le) (div_nonneg hB ha.le)
  have hvanish : Tendsto (fun t : ℝ => B/a*Real.exp (-a*t)) atTop (𝓝 0) := by
    simpa only [mul_zero] using (exp_neg_tendsto ha).const_mul (B/a)
  have hC : Cauchy (map Y atTop) := by
    refine Metric.cauchy_iff.mpr ⟨map_neBot,fun ε hε => ?_⟩
    obtain ⟨T,hT⟩ := eventually_atTop.mp (hvanish.eventually_lt_const hε)
    refine ⟨Y '' Ici (max 0 T), ?_, ?_⟩
    · exact eventually_atTop.mpr ⟨max 0 T,fun s hs => ⟨s,hs,rfl⟩⟩
    · rintro x ⟨x',hx,rfl⟩ y ⟨y',hy',rfl⟩
      rcases le_total x' y' with h | h
      · rw [dist_comm]
        exact (hd ((le_max_left _ _).trans hx) h).trans_lt (hT _ ((le_max_right _ _).trans hx))
      · exact (hd ((le_max_left _ _).trans hy') h).trans_lt (hT _ ((le_max_right _ _).trans hy'))
  obtain ⟨Z,hZ⟩ := cauchy_map_iff_exists_tendsto.mp hC
  refine ⟨Z,hZ,?_⟩
  apply le_of_tendsto ((hZ.sub tendsto_const_nhds).norm)
  filter_upwards [eventually_ge_atTop (0:ℝ)] with u hu
  simpa only [dist_eq_norm,mul_zero,Real.exp_zero,mul_one] using hd (le_refl (0:ℝ)) hu

end
end MAIS.O5SmallFlow
#print axioms MAIS.O5SmallFlow.small_profile
