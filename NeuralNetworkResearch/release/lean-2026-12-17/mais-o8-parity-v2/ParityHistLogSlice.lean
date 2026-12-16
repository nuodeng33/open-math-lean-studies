import ParityHistLog
/-! Compact weighted slopes and uniform one-step log-Jacobian cost. -/
noncomputable section
namespace MAIS.CoinLine.Parity.History
open Set Metric Finset
variable {ι : Type} {D : Dynamics ι} {n : ℕ} {r s : ℝ} {y : Plane}
  {w : Fin n → ι} {z : ListOf n}

open Real
variable {M H e : ℝ}

def coneSlice (M e : ℝ) : Set Slope := {A | smallSlope M A e}

theorem small_bound {A : Slope} (he : 0 ≤ e) (ha : smallSlope M A e) :
    ‖A‖ ≤ e * max M 1 := by
  have hn := (zero_le_one : (0:ℝ)≤1).trans (le_max_right M 1)
  refine A.opNorm_le_bound (mul_nonneg he hn) ?_
  intro v
  rw [Real.norm_eq_abs,mul_assoc]
  apply (ha v).trans
  apply mul_le_mul_of_nonneg_left _ he
  have hf : |v.1| ≤ ‖v‖ := by rw [← Real.norm_eq_abs]; exact norm_fst_le _
  apply max_le
  · exact (mul_le_mul_of_nonneg_right (le_max_left M 1) (abs_nonneg _)).trans
      (mul_le_mul_of_nonneg_left hf hn)
  · exact (norm_snd_le v).trans (le_mul_of_one_le_left (norm_nonneg v) (le_max_right M 1))

theorem compact_slice (M : ℝ) (he : 0 ≤ e) : IsCompact (coneSlice M e) := by
  apply (isCompact_closedBall (0 : Slope) (e * max M 1)).of_isClosed_subset
  · have hh : coneSlice M e =
        ⋂ v : Base, {A : Slope | |A v| ≤ e * max (M * |v.1|) ‖v.2‖} := by
      ext A
      simp only [coneSlice, smallSlope, Set.mem_iInter, mem_setOf_eq]
    rw [hh]
    exact isClosed_iInter fun v => isClosed_le
      (((continuous_id (X:=Slope)).clm_apply (continuous_const (y:=v))).abs) continuous_const
  · intro A hA
    rw [mem_closedBall,dist_zero_right]
    exact small_bound he hA

theorem convex_slice (M e : ℝ) : Convex ℝ (coneSlice M e) := by
  intro A ha B hb a b h₁ h₂ he v
  rw [ContinuousLinearMap.add_apply,ContinuousLinearMap.smul_apply,
    ContinuousLinearMap.smul_apply, smul_eq_mul, smul_eq_mul]
  refine (abs_add_le _ _).trans ?_
  rw [abs_mul,abs_mul,abs_of_nonneg h₁,abs_of_nonneg h₂]
  exact (add_le_add (mul_le_mul_of_nonneg_left (ha v) h₁)
    (mul_le_mul_of_nonneg_left (hb v) h₂)).trans_eq (by rw [←add_mul,he,one_mul])

end MAIS.CoinLine.Parity.History

