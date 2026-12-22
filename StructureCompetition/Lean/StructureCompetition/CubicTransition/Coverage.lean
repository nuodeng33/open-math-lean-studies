module

public import StructureCompetition.CubicTransition.EdgeProblem
public import StructureCompetition.CubicTransition.ProfilesMaximum
public import StructureCompetition.CubicMenus.Exact

@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus
open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {n k N : ℕ} {a b t α c : ℝ}

noncomputable def criticalHeight (t α : ℝ) (n k : ℕ) : ℝ :=
  (n:ℝ)^(-(1/t)) * (1 + α/(k:ℝ))

noncomputable def criticalProblem (d k : ℕ → ℕ) (t α : ℝ) : Problem :=
  edgeProblem d k (fun N => criticalHeight t α (d N) (k N))
    (fun N => (k N:ℝ)^(t+1)) t

lemma criticalHeight_normalized (hn : 0 < n) (t α : ℝ) (k : ℕ) :
    (n:ℝ)^(1/t) * criticalHeight t α n k = 1 + α/(k:ℝ) := by
  have hn' : 0 < (n:ℝ) := by positivity
  rw [criticalHeight,← mul_assoc,Real.rpow_neg hn'.le,mul_inv_cancel₀ (by positivity),one_mul]

lemma mass_threshold (hn : 0 < n) (hk : 0 < k) (ht : 1 ≤ t) (hb : 0 < b)
    (hz : 1 + 1/(t*(k:ℝ)) ≤ (n:ℝ)^(1/t)*b) :
    1 + 1/(k:ℝ) ≤ (n:ℝ)*b^t := by
  have hn' : 0 < (n:ℝ) := by positivity
  have ht' : 0 < t := by linarith
  have h₁ : 0 ≤ 1/(t*(k:ℝ)) := by positivity
  have h := (one_add_mul_self_le_rpow_one_add (show -1 ≤ 1/(t*(k:ℝ)) by linarith) ht).trans
    (Real.rpow_le_rpow (by positivity) hz ht'.le)
  rw [Real.mul_rpow (by positivity) hb.le,one_div t,Real.rpow_inv_rpow hn'.le ht'.ne',
    show t*(1/(t*(k:ℝ))) = 1/(k:ℝ) by field_simp] at h
  exact h

theorem high_fold_count (hn : 0 < n) (hk : 0 < k) (ht : 1 ≤ t) (hb : 0 < b)
    (hz : 1 + 1/(t*(k:ℝ)) ≤ (n:ℝ)^(1/t)*b) :
    cutCount n (outlierCap n b t) ≤ k := by
  let N := outlierCap n b t
  have hN : N ≤ n := outlierCap_le _ _ _
  have hn' : 0 < (n:ℝ) := by positivity
  have hk' : 0 < (k:ℝ) := by positivity
  have h := ((le_outlierCap_iff (n := n) (N := N) (t := t) hb).mp le_rfl).2
  have hl : (N:ℝ) * (1 + 1/(k:ℝ)) < n := by
    calc
      _ ≤ (N:ℝ)*((n:ℝ)*b^t) :=
        mul_le_mul_of_nonneg_left (mass_threshold hn hk ht hb hz) (by positivity)
      _ = (n:ℝ)*((N:ℝ)*b^t) := by ring
      _ < _ := mul_lt_of_lt_one_right hn' h
  rw [mul_add,mul_one,← mul_div_assoc,mul_one,← lt_sub_iff_add_lt',div_lt_iff₀ hk',
    ← Nat.cast_sub hN] at hl
  have hnum : N < k*(n-N) := by rw [mul_comm]; exact_mod_cast hl
  change N/(n-N+1)+1 ≤ k
  rw [Nat.succ_le_iff,Nat.div_lt_iff_lt_mul (by omega),Nat.mul_succ]
  omega

/-- The exact-coverage side of the transition is non-asymptotic.
It holds simultaneously on the whole closed ball and on the sphere. -/
theorem high_fold_zero (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (hz : 1 + 1/(t*(k:ℝ)) ≤ (n:ℝ)^(1/t)*(2*a^3))
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    W_R (cubic ht a) K k = 0 ∧ W_M (cubic ht a) K k = 0 := by
  obtain ⟨_,_,he,hz',_⟩ := cubic_threshold ht ha hn hK hSK hKB hk
  have hr := hz'.mpr (high_fold_count hn hk ht (by positivity) hz)
  exact ⟨hr,he.symm.trans hr⟩

theorem critical_zero (ht : 1 ≤ t) (ha : 0 < a) (hn : 0 < n) (hk : 0 < k)
    (hα : 1/t ≤ α) (he : 2*a^3 = criticalHeight t α n k)
    {K : Set (Schatten 𝕜 n ht)} (hK : IsCompact K)
    (hSK : Metric.sphere 0 1 ⊆ K) (hKB : K ⊆ Metric.closedBall 0 1) :
    W_R (cubic ht a) K k = 0 ∧ W_M (cubic ht a) K k = 0 := by
  refine high_fold_zero ht ha hn hk ?_ hK hSK hKB
  rw [he,criticalHeight_normalized hn,show 1/(t*(k:ℝ)) = (1/t)/(k:ℝ) by ring]
  exact add_le_add_right (div_le_div_of_nonneg_right hα (by positivity)) _

end StructureCompetition.CubicTransition
