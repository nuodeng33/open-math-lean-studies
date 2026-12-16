import ParityDead
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real MeasureTheory
open scoped Topology

theorem clamp_close (x y : ℝ) : |max x 0 - max y 0| ≤ |x-y| := by
  rw [abs_le]
  have h := neg_le_abs (x-y)
  have h' := le_abs_self (x-y)
  have h0 := abs_nonneg (x-y)
  cases le_total x 0 <;> cases le_total y 0 <;>
    simp only [max_def] <;> split_ifs <;> constructor <;> linarith

theorem read_close {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {S V : State} (h : V = update L eps η S) {i : Site}
    (hs : g (u S) i ≤ 1) (hv : g (u V) i ≤ 1) :
    |xread V i - xread S i| ≤ weight eps i * (2*|a S| + |a V|) := by
  have hw := weight_pos input.2.2.1 input.2.2.2.1.le i
  have hd : |xlinear V i - xlinear S i| ≤ weight eps i * |a S| := by
    have hg : |g (u V) i - g (u S) i| ≤ |a S| := h.symm ▸ step_cap he he' S i
    unfold xlinear
    rw [← mul_sub,abs_mul,abs_mul,abs_label,mul_one,abs_of_pos (by positivity : 0 < weight eps i/2)]
    exact mul_le_mul (by linarith) ((clamp_close _ _).trans hg) (abs_nonneg _) hw.le
  have h1 := abs_le.mp (xread_error hs)
  have h2 := abs_le.mp (xread_error hv)
  rw [abs_le] at hd ⊢
  constructor <;> linarith

theorem double_cross {x y z : ℝ} (h : 0 < y ↔ ¬0 < x) (h' : 0 < z ↔ ¬0 < y) :
    |x| + |y| < |z-y-(y-x)| := by
  by_cases hx : 0 < x
  · have hy := le_of_not_gt (mt h.mp (not_not.mpr hx))
    have hz := h'.mpr hy.not_gt
    rw [abs_of_pos hx,abs_of_nonpos hy,abs_of_pos (by linarith : 0 < z-y-(y-x))]
    linarith
  · have hy := h.mpr hx
    have hz := le_of_not_gt (mt h'.mp (not_not.mpr hy))
    rw [abs_of_nonpos (le_of_not_gt hx),abs_of_pos hy,
      abs_of_neg (by linarith : z-y-(y-x) < 0)]
    linarith

theorem no_double {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {S V W : State} (h : V = update L eps η S) (h' : W = update L eps η V)
    (hs : ∀ i : Site, g (u S) i ≤ 1) (hv : ∀ i : Site, g (u V) i ≤ 1)
    (hr : 0 < a V ↔ ¬0 < a S) (hr' : 0 < a W ↔ ¬0 < a V) : False := by
  have hb : |∑ i : Site, (xread V i - xread S i)| ≤ 2*|a S| + |a V| := by
    apply le_trans (abs_sum_le_sum_abs _ _)
    apply le_trans (sum_le_sum fun i _ => read_close he he' h (hs i) (hv i))
    rw [← sum_mul,total_weight (by decide : 0<L),one_mul]
  have hi : a V - a S = η * ∑ i : Site, xread S i := by
    rw [h,read_step,add_sub_cancel_left]
    rfl
  have hj : a W - a V = η * ∑ i : Site, xread V i := by
    rw [h',read_step,add_sub_cancel_left]
    rfl
  have hd := double_cross hr hr'
  rw [hj,hi,← mul_sub,← sum_sub_distrib,abs_mul,abs_of_pos he] at hd
  have hg := hd.trans_le (mul_le_mul_of_nonneg_left hb he.le)
  have hl : η ≤ 1/2 := by unfold ηA at he'; linarith
  linarith [mul_le_mul_of_nonneg_right hl
    (show 0 ≤ 2*|a S| + |a V| by positivity), abs_nonneg (a V)]

theorem alternating_live {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    {Y : ℕ → State} (hy : motion η Y) (hr : Alternates Y) {U : Hidden}
    (hu : Tendsto (fun n => u (Y n)) atTop (𝓝 U)) :
    ∃ i : Site, 0 < g U i := by
  by_contra! h
  have hh : ∀ᶠ n in atTop, ∀ i : Site, g (u (Y n)) i ≤ 1 := by
    apply eventually_all.mpr
    intro i
    exact (g_limit hu i).eventually (ge_mem_nhds ((h i).trans_lt zero_lt_one))
  obtain ⟨k,hk⟩ := eventually_atTop.mp (hh.and hr)
  obtain ⟨h0,h1⟩ := hk k le_rfl
  obtain ⟨h2,h3⟩ := hk (k+1) (Nat.le_succ _)
  exact no_double he he' (hy k) (hy (k+1)) h0 h2 h1 h3

def ReversalInput (η : ℝ) : Prop :=
  ∀ᵐ S : State ∂volume, let Y := fun n => Z η n S;
    Reverses Y → Alternates Y ∧ ∃ U, Tendsto (fun n => u (Y n)) atTop (𝓝 U)

theorem limit_of_reversal {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hr : ReversalInput η) : LimitInput η := by
  filter_upwards [hr] with S hS
  intro Y h
  obtain ⟨halt,U,hu⟩ := hS h
  exact ⟨halt,alternating_zero he (physical_motion η S) halt hu,U,hu,
    alternating_live he he' (physical_motion η S) halt hu⟩

theorem limits_of_reversal {η : ℝ} (he : 0 < η) (he' : η ≤ ηA)
    (hr : ReversalInput η) {σ : ℝ} (hσ : 0 < σ) :
    Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) :=
  limits_of_endpoint he he' (endpoint_of_limit he (limit_of_reversal he he' hr)) hσ

end MAIS.CoinLine.Parity
