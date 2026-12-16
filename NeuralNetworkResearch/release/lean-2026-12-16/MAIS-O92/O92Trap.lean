import O92Energy

/-! # MAIS-O92: a continuous-time local trap is null
This uses real time, not an Euler approximation. The selected neighborhood
works for every observation time. -/
open MeasureTheory Filter Topology Metric Set Real
open scoped RealInnerProductSpace
namespace O92.Avoid
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F : E → E} {x y : ℝ → E} {a c r : ℝ} {p : E}

def trapped (F : E → E) (U : Set E) (a : ℝ) : Set E :=
  {u | ∃ x, Path F x ∧ x a = u ∧ ∀ t, a ≤ t → x t ∈ U}

def Expands (F : E → E) (p : E) : Prop :=
  ∃ A : E →L[ℝ] E, HasStrictFDerivAt F A p ∧ sym A ∧ ∃ w, 0 < ⟪A w,w⟫

theorem cone (B : E →L[ℝ] E) (hs : sym B) (hc : 0 < c)
    (h : ∀ u ∈ ball p r, ∀ v ∈ ball p r, c * energy B (u-v) ≤ ⟪B (u-v),F u-F v⟫)
    (ha : 0 ≤ a) {u v : E} (hu : u ∈ trapped F (ball p r) a)
    (hv : v ∈ trapped F (ball p r) a) : energy B (u-v) ≤ 0 := by
  obtain ⟨x,hx,rfl,hbx⟩ := hu
  obtain ⟨y,hy,rfl,hby⟩ := hv
  have hlim : Tendsto (fun t => exp (-2*c*t) * (‖B‖*(r+r)^2)) atTop (𝓝 0) := by
    have hm : -2*c < 0 := by linarith
    simpa [Function.comp_def] using
      (tendsto_exp_atBot.comp (tendsto_id.const_mul_atTop_of_neg hm)).mul_const (‖B‖*(r+r)^2)
  apply nonpos_of_mul_nonpos_right _ (exp_pos (-2*c*a))
  apply ge_of_tendsto hlim
  filter_upwards [eventually_ge_atTop a] with b hb
  have hδ : ‖x b - y b‖ ≤ r+r := by
    rw [← dist_eq_norm]
    exact (dist_triangle (x b) p (y b)).trans (add_le_add
      (mem_ball.mp (hbx b hb)).le (mem_ball'.mp (hby b hb)).le)
  apply (propagate hx hy ha hb B hs c (fun t ht =>
    h _ (hbx t ht.1.le) _ (hby t ht.1.le))).trans
  apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
  calc
    _ ≤ ‖B (x b-y b)‖ * ‖x b-y b‖ := real_inner_le_norm _ _
    _ ≤ ‖B‖ * ‖x b-y b‖ * ‖x b-y b‖ :=
      mul_le_mul_of_nonneg_right (B.le_opNorm _) (norm_nonneg _)
    _ = ‖B‖ * ‖x b-y b‖ ^ 2 := by ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hδ _) (norm_nonneg _)

variable [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]

theorem local_null (μ : Measure E) [Measure.IsAddHaarMeasure μ] (h : Expands F p) :
    ∃ U ∈ 𝓝 p, ∀ a : ℝ, 0 ≤ a → μ (trapped F U a) = 0 := by
  obtain ⟨A,hA,hS,w,hw⟩ := h
  obtain ⟨c,B,ε,hc,hε,hs,hpos,hB,hbound⟩ := shift hS hw
  obtain ⟨r,hr,herr⟩ := Metric.mem_nhds_iff.mp (hA.isLittleO.bound hε)
  rw [← ball_prod_same] at herr
  have hq (u : E) (hu : u ∈ ball p r) (v : E) (hv : v ∈ ball p r) :
      c * energy B (u-v) ≤ ⟪B (u-v),F u-F v⟫ := by
    apply quadratic hB
    exact (show ‖F u - F v - A (u-v)‖ ≤ ε * ‖u-v‖ from
      herr (show (u,v) ∈ ball p r ×ˢ ball p r from ⟨hu,hv⟩)).trans (hbound _)
  refine ⟨ball p r,ball_mem_nhds _ hr,?_⟩
  intro a ha
  have hb : trapped F (ball p r) a ⊆ closedBall p r := by
    rintro _ ⟨x,_,rfl,hx⟩
    exact ball_subset_closedBall (hx _ le_rfl)
  have hc' : IsClosed {z : E | energy B z ≤ 0} :=
    isClosed_le (B.continuous.inner continuous_id) continuous_const
  apply MAIS.Cone.null_of_closed_forbidden μ hb hc'
    (fun _ hu _ hv => cone B hs hc hq ha hu hv) w
  intro t ht
  change ¬ energy B (t • w) ≤ 0
  have he : energy B (t • w) = t^2 * energy B w := by
    rw [energy,energy,map_smul,real_inner_smul_left,real_inner_smul_right]
    ring
  exact not_le.mpr (he.symm ▸ mul_pos (sq_pos_of_ne_zero ht) hpos)

end
end O92.Avoid

#print axioms O92.Avoid.local_null
