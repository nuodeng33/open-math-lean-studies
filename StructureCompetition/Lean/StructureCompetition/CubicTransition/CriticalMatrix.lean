module

public import StructureCompetition.CubicTransition.CriticalLaw
public import StructureCompetition.CubicTransition.Transfer
public import StructureCompetition.CubicTransition.FixedMinimum

/-! CUBIC-TRANSITION (3) for the robust and stable matrix games, with the uniform count law. -/
@[expose] public section

namespace StructureCompetition.CubicTransition

open Filter Topology Set Spacing CubicMenus

open scoped Matrix.Norms.L2Operator

variable {𝕜 : Type*} [RCLike 𝕜] {d k : ℕ → ℕ} {t α c : ℝ}


theorem critical_height_pos (t α : ℝ) (hd : ∀ᶠ N in atTop, 0 < d N)
    (hk : Tendsto k atTop atTop) :
    ∀ᶠ N in atTop, 0 < criticalHeight t α (d N) (k N) := by
  have hK : Tendsto (fun N => (k N:ℝ)) atTop atTop := tendsto_natCast_atTop_atTop.comp hk
  filter_upwards [hd,critical_norm_pos hK α] with N hn h
  exact mul_pos (Real.rpow_pos_of_pos (by positivity) _) h

theorem critical_edge_spacing (ht : 1 ≤ t) (hα : α < 1/t)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0)) :
    ∃ c : ℝ, IsLevel 0 (criticalG t α) c ∧
      (∀ b, IsLevel 0 (criticalG t α) b → b = c) ∧
      Tendsto (criticalProblem d k t α).optimum atTop (𝓝 c) ∧
      CutLimit d k (fun N => criticalHeight t α (d N) (k N))
        (fun N => (k N:ℝ)^(t+1)) t c (distribution (criticalG t α c)) := by
  obtain ⟨c,hc,hu,hv,hm⟩ := critical_spacing (critical_edge_fine t α hd hk hkd) ht hα
    (critical_sequential_law ht α hd hk hkd) (critical_long_gap_law ht α hd hk hkd)
  exact ⟨c,hc,hu,hv,transfer_cuts ht hd ((critical_height_pos t α hd hk).mono fun _ h => h.le)
    (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hm⟩

/-- No rate assumption on the mesh beyond k/n → 0 and no optimality
or differentiability assumption on a sequence of cut spacings. -/
theorem critical_matrix_limit (ht : 1 ≤ t) (hα : α < 1/t)
    (hd : ∀ᶠ N in atTop, 0 < d N) (hk : Tendsto k atTop atTop)
    (hkd : Tendsto (fun N => (k N:ℝ)/d N) atTop (𝓝 0))
    {a : ℕ → ℝ} (ha : ∀ᶠ N in atTop, 2*(a N)^3 = criticalHeight t α (d N) (k N))
    {K : (N : ℕ) → Set (Schatten 𝕜 (d N) ht)}
    (hK : ∀ᶠ N in atTop, IsCompact (K N) ∧ Metric.sphere 0 1 ⊆ K N ∧
      K N ⊆ Metric.closedBall 0 1) :
    ∃ c : ℝ, IsLevel 0 (criticalG t α) c ∧
      (∀ b, IsLevel 0 (criticalG t α) b → b = c) ∧
      Tendsto (fun N => (k N:ℝ)^(t+1) * (W_R (cubic ht (a N)) (K N) (k N)) ^ t)
        atTop (𝓝 c) ∧
      Tendsto (fun N => (k N:ℝ)^(t+1) * (W_M (cubic ht (a N)) (K N) (k N)) ^ t)
        atTop (𝓝 c) ∧
      CutLimit d k (fun N => criticalHeight t α (d N) (k N))
        (fun N => (k N:ℝ)^(t+1)) t c (distribution (criticalG t α c)) := by
  obtain ⟨c,hc,hu,hv,hcut⟩ := critical_edge_spacing ht hα hd hk hkd
  have ha' : ∀ᶠ N in atTop, 0 < a N ∧ 2*(a N)^3 = criticalHeight t α (d N) (k N) := by
    filter_upwards [ha,critical_height_pos t α hd hk] with N he hp
    refine ⟨?_,he⟩
    by_contra! hn
    have h := mul_nonpos_of_nonneg_of_nonpos (sq_nonneg (a N)) hn
    rw [← he,pow_succ] at hp
    linarith
  obtain ⟨hr,hm⟩ := transfer_matrices (height := fun N => criticalHeight t α (d N) (k N))
    (scale := fun N => (k N:ℝ)^(t+1)) ht hd hk ha'
    (Eventually.of_forall fun _ => Real.rpow_nonneg (Nat.cast_nonneg _) _) hK hv
  exact ⟨c,hc,hu,hr,hm,hcut⟩

end StructureCompetition.CubicTransition
