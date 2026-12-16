import ParityExcess

noncomputable section
namespace MAIS.CoinLine.Parity
open Finset Mixed Real Filter
open scoped Topology
variable {C ρ δ η M₀ K W k M H σ T : ℝ} {Y : ℕ → State} {U : Hidden}

def floorR (A M₀ : ℝ) :=
  min unitFee (unitFee/(1+exp (M₀*(1655*(A+3000000*A+M₀^2+1)))))

theorem floorR_pos (A M₀ : ℝ) : 0 < floorR A M₀ :=
  lt_min fee_pos (div_pos fee_pos (by positivity))

theorem expected_floor (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) {A : ℝ}
    (hb : ∀ n, spent η Y n ≤ A) (hi : energy (unpack (Y 0)) ≤ A) (n : ℕ) :
    floorR A M₀ ≤ R (Y n) := by
  apply min_le_iff.mpr
  rcases le_total M₀ |a (Y n)| with hm|hm
  · left
    obtain ⟨s,hs⟩ := pick_sign (Y n)
    apply wrong_mass hs
    intro hc
    apply high_not_capped h he ht hy hr hs hm
    intro i hv
    exact (hc i hv).trans (mul_nonneg h.small.le (abs_nonneg _))
  right
  apply residual_floor (reversal_live hy hr n) hm
  have hf : size (u (Y n)) = imbalance (Y n)+(a (Y n))^2 := by unfold imbalance size;ring
  have hv := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hv
  have h0 : imbalance (Y 0) ≤ A := by
    rw [energy_row] at hi
    unfold imbalance
    unfold size at hi
    linarith [sq_nonneg (a (Y 0))]
  linarith [upper_cost he hy n,hb n,size_ge (u (Y n)),sq_nonneg (‖u (Y n)‖-1/2)]

def ToEnd (η : ℝ) (Y : ℕ → State) (U : Hidden) :=
  motion η Y ∧ (∀ n, a (Y n) ≠ 0) ∧ Reverses Y ∧
    Tendsto (fun n => a (Y n)) atTop (𝓝 0) ∧ Tendsto (fun n => u (Y n)) atTop (𝓝 U)

def Tight (η : ℝ) :=
  (∀ Y U, ToEnd η Y U → ∀ n, size U+spent η Y n+127/64*(a (Y 0))^2 ≤ energy (unpack (Y 0))) ∧
  (∀ A : ℝ, ∃ d : ℝ, 0 < d ∧ ∀ Y U, ToEnd η Y U → energy (unpack (Y 0)) ≤ A →
    ∀ n, d * (∑ i ∈ range n, (a (Y i))^2) ≤ energy (unpack (Y 0))-size U)

theorem thermal_tight : ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → Tight η := by
  obtain ⟨C,ρ,δ,M₀,h⟩ := barrier_exists
  have hp : 0 < ρ/4000000 := div_pos h.small (by norm_num)
  filter_upwards [low_witness h,gt_mem_nhds hp] with η hl hη
  intro he
  have ht : 4000000*η ≤ ρ := by linarith
  have h1 (Y U) (hu : ToEnd η Y U) (n : ℕ) :
      size U+spent η Y n+127/64*(a (Y 0))^2 ≤ energy (unpack (Y 0)) := by
    obtain ⟨hy,ha,hr,hz,hu'⟩ := hu
    obtain ⟨K,W,k,H,T,hx,hg,hb⟩ := hl he Y hy ha hr
    exact terminal_account h he ht hy ha hr hx hg hb hz hu' n
  refine ⟨h1,?_⟩
  intro A
  have hd := floorR_pos A M₀
  refine ⟨(η*floorR A M₀)^2,pow_pos (mul_pos he hd) _,?_⟩
  intro Y U hu he0 n
  have hs (m : ℕ) : spent η Y m ≤ A := by
    linarith only [h1 Y U hu m,he0,(sq_nonneg _).trans (size_ge U),sq_nonneg (a (Y 0))]
  apply le_trans _ (show spent η Y n ≤ energy (unpack (Y 0))-size U by
    linarith only [h1 Y U hu n,sq_nonneg (a (Y 0))])
  rw [mul_sum]
  apply sum_le_sum
  intro i _
  rw [←mul_pow,←sq_abs (η*floorR A M₀*a (Y i)),abs_mul,abs_of_pos (mul_pos he hd)]
  apply pow_le_pow_left₀ (mul_nonneg (mul_pos he hd).le (abs_nonneg _))
  rw [mul_right_comm,τ]
  exact mul_le_mul_of_nonneg_left (expected_floor h he ht hu.1 hu.2.2.1 hs he0 i)
    (mul_nonneg he.le (abs_nonneg _))

end MAIS.CoinLine.Parity
