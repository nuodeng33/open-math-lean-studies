import ParitySplice
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real MeasureTheory
open scoped Topology

variable {C ρ δ M₀ H η T : ℝ} {Y : ℕ → State} {V : ℕ → ℝ}

theorem upper_cost (he : 0 < η) (hy : motion η Y) (n : ℕ) :
    imbalance (Y n) ≤ imbalance (Y 0) + 3000000*spent η Y n := by
  induction n with
  | zero => simp [spent]
  | succ n ih =>
    have h := imbalance_residual he (Y n)
    rw [←hy n] at h
    linarith [spent_inc η Y n,sq_nonneg (η*G (Y n))]

attribute [local irreducible] live

theorem residual_floor {S : State} {A J : ℝ} (hs : (live L (u S)).Nonempty)
    (ha : |a S| ≤ A) (hj : ‖u S‖ ≤ J) :
    unitFee/(1+exp (A*(1655*J))) ≤ R S := by
  obtain ⟨i,hi⟩ := hs
  have hg := gate_pos (S:=S) (i:=i) hi
  have hf : f S (x i) = a S*g (u S) i := by
    rw [f,Fin.sum_univ_one]
    change a S * max (g (u S) i) 0 = _
    rw [max_eq_left hg.le]
  have hh : label i*f S (x i) ≤ A*(1655*J) := by
    apply le_trans (le_abs_self _)
    rw [hf,abs_mul,abs_label,one_mul,abs_mul]
    apply mul_le_mul ha _ (abs_nonneg _) ((abs_nonneg _).trans ha)
    exact (gate_bound _ _).trans (mul_le_mul_of_nonneg_left hj (by norm_num))
  have he := Real.exp_le_exp.mpr hh
  have hw : unitFee ≤ weight eps i := by
    have ht : 2*unitFee ≤ weight eps i := by
      unfold unitFee
      rw [mul_div_cancel₀ _ (show (2:ℝ) ≠ 0 by norm_num)]
      exact weight_lb input.2.2.2.1.le i
    linarith [fee_pos]
  apply le_trans _ (single_le_sum (f:=β S) (fun j _ => (β_pos S j).le) hi)
  unfold β Mixed.residual
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  exact mul_le_mul hw (by linarith) (by positivity) (weight_pos input.2.2.1 input.2.2.2.1.le i).le

theorem uniform_residual (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) {B : ℝ} (hb : ∀ n, spent η Y n ≤ B) :
    ∃ d : ℝ, 0 < d ∧ ∀ n, d ≤ R (Y n) := by
  let J := imbalance (Y 0)+3000000*B+M₀^2+1
  let d := unitFee/(1+exp (M₀*(1655*J)))
  have hd : 0 < d := by unfold d;exact div_pos fee_pos (by positivity)
  refine ⟨min unitFee d,lt_min fee_pos hd,?_⟩
  intro n
  apply min_le_iff.mpr
  rcases le_total M₀ |a (Y n)| with hm|hm
  · left
    obtain ⟨s,hs⟩ := pick_sign (Y n)
    apply wrong_mass hs
    intro hc
    apply high_not_capped h he ht hy hr hs hm
    intro i hi
    exact (hc i hi).trans (mul_nonneg h.small.le (abs_nonneg _))
  right
  apply residual_floor (reversal_live hy hr n) hm
  have hf : size (u (Y n)) = imbalance (Y n)+(a (Y n))^2 := by unfold size imbalance;ring
  have hv := pow_le_pow_left₀ (abs_nonneg _) hm 2
  rw [sq_abs] at hv
  unfold J
  linarith [upper_cost he hy n,hb n,size_ge (u (Y n)),sq_nonneg (‖u (Y n)‖-1/2)]

theorem spent_paid (h : Barrier C ρ δ M₀) (he : 0 < η) (ht : 4000000*η ≤ ρ)
    (hy : motion η Y) (hr : Reverses Y) {B : ℝ} (hb : ∀ n, spent η Y n ≤ B) :
    paid Y := by
  obtain ⟨d,hd,hR⟩ := uniform_residual h he ht hy hr hb
  unfold paid
  apply summable_of_sum_range_le (fun n => sq_nonneg _) (c:=B/(η*d)^2)
  intro n
  rw [le_div_iff₀ (by positivity),sum_mul]
  apply le_trans _ (hb n)
  apply sum_le_sum
  intro i _
  rw [←mul_pow,←sq_abs (a (Y i)*(η*d)),abs_mul,abs_of_pos (mul_pos he hd)]
  apply pow_le_pow_left₀ (by positivity)
  unfold τ
  rw [←mul_assoc,mul_comm |a (Y i)| η]
  exact mul_le_mul_of_nonneg_left (hR i) (by positivity)

def LowInput (ρ M₀ η : ℝ) :=
  ∀ Y : ℕ → State, motion η Y → (∀ n, a (Y n) ≠ 0) → Reverses Y →
    ∃ H T V, 3000001 ≤ H*ρ*unitFee ∧ LowBudget M₀ H T η Y V

theorem action_of_low (h : Barrier C ρ δ M₀) (he : 0 < η) (he' : η ≤ ηA)
    (ht : 4000000*η ≤ ρ) (hi : LowInput ρ M₀ η) : ActionInput η := by
  filter_upwards [clean_readouts η] with S ha hr
  have hy := physical_motion η S
  obtain ⟨H,T,V,hh,hb⟩ := hi _ hy ha hr
  obtain ⟨B,hB⟩ := splice_bound h he he' ht hy ha hr hb hh
  exact spent_paid h he ht hy hr hB

theorem limits_of_low (h : Barrier C ρ δ M₀) :
    ∀ᶠ η : ℝ in 𝓝 (0:ℝ), 0 < η → LowInput ρ M₀ η →
    ∀ σ : ℝ, 0 < σ → Tendsto (fun k => q η σ (2*k)) atTop (𝓝 (limitMass η σ 0)) ∧
    Tendsto (fun k => q η σ (2*k+1)) atTop (𝓝 (limitMass η σ 1)) := by
  have hp : 0 < ρ/4000000 := div_pos h.small (by norm_num)
  filter_upwards [limits_of_action,gt_mem_nhds ηA_pos,gt_mem_nhds hp] with η h0 h1 h2
  intro he hi
  exact h0 he (action_of_low h he h1.le (by linarith) hi)

end MAIS.CoinLine.Parity
