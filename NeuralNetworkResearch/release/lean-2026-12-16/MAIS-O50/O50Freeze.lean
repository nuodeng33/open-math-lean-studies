import O50Model
import O50Data

/-! # MAIS-O50: all Clarke trajectories on the sign event are constant
The small-input residual estimate is uniform even at the atomic all-zero input. -/

open Set MeasureTheory O50.Data
namespace O50
noncomputable section

private theorem scalar {a b t κ K r d : ℝ} (hk : 0 < κ) (hK : 0 < K)
    (hr : 0 < r) (ht : 0 ≤ t) (hd : 0 ≤ d)
    (ha : a ≤ K*r-κ*t) (hb : b ≤ K*r-κ*t) (he : |a-b| ≤ K*d) :
    |(t-max a 0)^2 - (t-max b 0)^2| ≤ 2 * (K / κ + K) * K * r * d := by
  by_cases h : K*r-κ*t ≤ 0
  · rw [max_eq_right (ha.trans h),max_eq_right (hb.trans h),sub_self,abs_zero]
    positivity
  have hx : t ≤ K/κ*r := by
    rw [div_mul_eq_mul_div, le_div_iff₀ hk]; linarith
  have hi (y : ℝ) (hy : y ≤ K*r-κ*t) : |t - max y 0| ≤ (K/κ + K)*r := by
    rw [add_mul]
    have hu : max y 0 ≤ K*r := max_le (by nlinarith) (by positivity)
    exact abs_le.mpr ⟨by linarith, by linarith [le_max_right y 0, mul_pos hK hr]⟩
  rw [sq_sub_sq, abs_mul]
  have h1 := (abs_add_le (t-max a 0) (t-max b 0)).trans (add_le_add (hi a ha) (hi b hb))
  have h2 : |t-max a 0-(t-max b 0)| ≤ K*d := by
    rw [sub_sub_sub_cancel_left, abs_sub_comm]
    exact (abs_max_sub_max_le_abs _ _ _).trans he
  have hm := mul_le_mul h2 h1 (abs_nonneg _) (by positivity)
  linarith only [hm]

variable {m k : ℕ} {p : Param m k} {S : ℝ}

def risk (S : ℝ) (p : Param m k) := ∫ x, cost p x ∂dataLaw m S

theorem risk_integrable (h0 : 0 ≤ S) (h1 : S ≤ 1) (p : Param m k) :
    Integrable (cost p) (dataLaw m S) := by
  apply integrable_dataLaw h0 h1
  unfold cost out decoder hidden
  fun_prop

theorem risk_estimate [NeZero m] (h0 : 0 ≤ S) (h1 : S ≤ 1)
    (hp : Initial p) : VanishingSlope (risk S) p := by
  letI : Fact (0 ≤ S) := ⟨h0⟩
  letI : Fact (S ≤ 1) := ⟨h1⟩
  letI : IsProbabilityMeasure (dataLaw m S) := by unfold dataLaw; infer_instance
  obtain ⟨κ,hκ,hm⟩ := margin hp
  have hk := Kpos p
  let A := 2*(K p / κ + K p)*K p
  have hm' : (0:ℝ) < m := by exact_mod_cast Nat.pos_of_ne_zero (NeZero.ne m)
  refine ⟨m*A, by unfold A; positivity, ?_⟩
  intro r hr hu y z hy hz
  unfold risk
  rw [← integral_sub (risk_integrable h0 h1 y) (risk_integrable h0 h1 z), ← Real.norm_eq_abs]
  refine (norm_integral_le_of_norm_le_const (C:=m*A*r*‖y-z‖) ?_).trans_eq (by simp)
  filter_upwards [dataLaw_ae_cube m S] with x hx'
  have hx : Cube x := mem_univ_pi.mp hx'
  have ub (w : Param m k) (hw : ‖w-p‖ < r) (i : Fin m) :
      decoder w x i ≤ K p*r - κ*x i := by
    have hh := decoder_lip (hw.trans_le hu) (show ‖p-p‖ < 1 by simp) hx i
    have hsum := Finset.single_le_sum (f:=x) (fun j _ => (hx j).1) (Finset.mem_univ i)
    linarith [(abs_le.mp hh).2, hm x hx i, mul_lt_mul_of_pos_left hw hk,
              mul_le_mul_of_nonneg_left hsum hκ.le]
  rw [Real.norm_eq_abs, cost, cost, ← Finset.sum_sub_distrib]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ _i : Fin m, A * r * ‖y-z‖ := by
      refine Finset.sum_le_sum fun i _ => scalar hκ hk hr (hx i).1 (norm_nonneg _)
        (ub y hy i) (ub z hz i) (decoder_lip (hy.trans_le hu) (hz.trans_le hu) hx i)
    _ = _ := by simp [mul_assoc]

theorem sign_freeze [NeZero m] (h0 : 0 ≤ S) (h1 : S ≤ 1) {γ : ℝ → Param m k}
    (hp : Initial (γ 0)) (hf : Flow (risk S) γ) :
    ∀ t, 0 ≤ t → γ t = γ 0 :=
  fun _ ht => frozen (risk_estimate h0 h1 hp) hf ht

end
end O50

#print axioms O50.risk_estimate
#print axioms O50.sign_freeze
