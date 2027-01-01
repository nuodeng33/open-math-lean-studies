module

public import LogRank.TemperFlowScore

/-! Small discarded marginals leave the required two-sided score. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TemperFlow

open Finset Matrix Moment Graft
open scoped Classical
variable {H L Z Y : Type} [Fintype H] [Fintype L] [Fintype Z] [Fintype Y]
  {m : ℕ} {k a : ℝ} {Q : Matrix Z (H × L) ℝ} {P : Matrix H H ℝ} {R : Matrix L L ℝ}
  {S : Y → Matrix H (Fin m) ℝ} {T : Y → Matrix L (Fin m) ℝ}

private theorem tolerance (hk : 100 ≤ k) (ha : 1 ≤ k^1207*a) :
    1/k^12000 ≤ a^2/k^9 := by
  have hk₀ : 1 ≤ k := le_trans (by norm_num) hk
  have hk₁ := zero_lt_one.trans_le hk₀
  have he : 1 ≤ k^2414*a^2 := by
    have h := one_le_pow₀ ha (n := 2)
    rw [mul_pow,← pow_mul] at h
    exact h
  rw [div_le_div_iff₀ (by positivity) (by positivity),one_mul]
  apply (le_mul_of_one_le_left (show 0 ≤ k^9 by positivity) he).trans
  rw [mul_comm (k^2414),mul_assoc,← pow_add]
  exact mul_le_mul_of_nonneg_left (pow_le_pow_right₀ hk₀ (by decide)) (sq_nonneg _)

theorem paired [Nonempty Y] (hk : 100 ≤ k) (ha : 1 ≤ k^1207*a)
    (hQ : Contractive Q) (hS : ∀ i, Angle.mass (S i) ≤ 1) (hT : ∀ i, Angle.mass (T i) ≤ 1)
    (hs : Graft.Thin S) (ht : Graft.Thin T) (h : a^2/k^8 ≤ Score Q S T)
    (hp : Trim k S P) (hr : Trim k T R) (h₁ : loss P S ≤ 1/k^12000)
    (h₂ : loss R T ≤ 1/k^12000) :
    a^2/k^9 ≤ Score Q (keep P S) (keep R T) ∧
      Graft.Flat k (keep P S) ∧ Graft.Flat k (keep R T) ∧ Graft.Thin (keep P S) ∧ Graft.Thin (keep R T) := by
  refine ⟨?_,hp.flat,hr.flat,hp.thin hs,hr.thin ht⟩
  have hk₀ : 0 < k := by linarith
  have he : 100*(a^2/k^9) ≤ a^2/k^8 := by
    apply (mul_le_mul_of_nonneg_right hk (show 0 ≤ a^2/k^9 by positivity)).trans
    rw [show k^9 = k*k^8 by rw [pow_succ'],mul_div_assoc',mul_div_mul_left _ _ hk₀.ne']
  have h₀ := (he.trans h).trans (score_bound (R := R) hQ hp.rest hS hT)
  have hu := tolerance hk ha
  linarith only [h₀,h₁.trans hu,h₂.trans hu,show 0 ≤ a^2/k^9 by positivity]

end LogRank.TemperFlow
