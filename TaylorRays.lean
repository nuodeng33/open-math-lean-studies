module

public import ConfluentRayLimit
public import Mathlib.Analysis.Analytic.Basic

@[expose] public section

/-! Identifying the actual homogeneous leading Taylor part from genuine
finite ray limits. No one-variable ratio bound is made uniform by fiat. -/
open Filter Topology Asymptotics
open scoped BigOperators

namespace IE28
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

theorem analytic_ray_partial_limit {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    (h : HasFPowerSeriesAt f p (0 : E)) (v : E) (k : ℕ)
    (hv : ∀ j < k, p j (fun _ => v) = 0) :
    Tendsto (fun ε : ℝ => f (ε • v) / ε^k) (𝓝[≠] 0) (𝓝 (p k (fun _ => v))) := by
  have hsmul (ε : ℝ) (j : ℕ) : p j (fun _ => ε • v) = ε^j * p j (fun _ => v) := by
    simpa only [Finset.prod_const,Finset.card_univ,Fintype.card_fin,smul_eq_mul] using
      (p j).map_smul_univ (fun _ : Fin j => ε) (fun _ : Fin j => v)
  have hp (ε : ℝ) : p.partialSum (k+1) (ε • v) = ε^k * p k (fun _ => v) := by
    unfold FormalMultilinearSeries.partialSum
    rw [Finset.sum_range_succ,hsmul]
    have H : ∑ i ∈ Finset.range k, p i (fun _ => ε • v) = 0 := by
      apply Finset.sum_eq_zero
      intro i hi
      rw [hsmul,hv i (Finset.mem_range.mp hi),mul_zero]
    rw [H,zero_add]
  obtain ⟨C,hC,hbig⟩ := (h.isBigO_sub_partialSum_pow (k+1)).exists_nonneg
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have hscale : Tendsto (fun ε : ℝ => ε • v) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [zero_smul] using ht.smul (tendsto_const_nhds : Tendsto (fun _ : ℝ => v) (𝓝[≠] 0) (𝓝 v))
  have hn : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
  have hB : ∀ᶠ ε : ℝ in 𝓝[≠] 0,
      ‖f (ε • v) / ε^k - p k (fun _ => v)‖ ≤ ‖ε‖*(C*‖v‖^(k+1)) := by
    filter_upwards [hscale.eventually hbig.bound, hn] with ε H hε
    rw [zero_add,hp,norm_pow,_root_.norm_norm] at H
    have H' : ε^k * (f (ε • v) / ε^k - p k (fun _ => v)) =
        f (ε • v) - ε^k * p k (fun _ => v) := by
      rw [mul_sub, mul_div_cancel₀ _ (pow_ne_zero _ hε)]
    rw [← H', norm_mul, norm_pow, norm_smul, mul_pow, pow_succ ‖ε‖ k] at H
    have hR : C * (‖ε‖^k*‖ε‖ * ‖v‖^(k+1)) = ‖ε‖^k * (‖ε‖*(C*‖v‖^(k+1))) := by ring
    rw [hR] at H
    exact le_of_mul_le_mul_left H (pow_pos (norm_pos_iff.mpr hε) _)
  have hR : Tendsto (fun ε : ℝ => ‖ε‖*(C*‖v‖^(k+1))) (𝓝[≠] 0) (𝓝 0) := by
    simpa only [norm_zero,zero_mul] using ht.norm.mul_const (C*‖v‖^(k+1))
  rw [tendsto_iff_norm_sub_tendsto_zero]
  exact squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) hB hR

theorem analytic_ray_identifies_coefficients
    {f : E → ℝ} {p : FormalMultilinearSeries ℝ E ℝ}
    (h : HasFPowerSeriesAt f p (0 : E)) (v : E) (m : ℕ) (L : ℝ)
    (hL : Tendsto (fun ε : ℝ => f (ε • v) / ε^m) (𝓝[≠] 0) (𝓝 L)) :
    (∀ j < m, p j (fun _ => v) = 0) ∧ p m (fun _ => v) = L := by
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[≠] 0) (𝓝 0) := nhdsWithin_le_nhds
  have Hz (j : ℕ) (hj : j < m) :
      Tendsto (fun ε : ℝ => f (ε • v) / ε^j) (𝓝[≠] 0) (𝓝 0) := by
    have H := hL.mul (ht.pow (m-j))
    rw [zero_pow (Nat.ne_of_gt (Nat.sub_pos_of_lt hj)), mul_zero] at H
    refine H.congr' ?_
    have hn : ∀ᶠ ε : ℝ in 𝓝[≠] 0, ε ≠ 0 := self_mem_nhdsWithin
    filter_upwards [hn] with ε hε
    have hE : ε^m = ε^j * ε^(m-j) := by rw [← pow_add, ← Nat.add_sub_assoc hj.le, Nat.add_sub_cancel_left]
    rw [hE]
    field_simp [pow_ne_zero _ hε]
  have H (j : ℕ) : j < m → p j (fun _ => v) = 0 := by
    induction j using Nat.strong_induction_on with
    | ind j ih =>
      intro hj
      exact tendsto_nhds_unique (analytic_ray_partial_limit h v j (fun k hk => ih k hk (hk.trans hj))) (Hz j hj)
  exact ⟨H,tendsto_nhds_unique (analytic_ray_partial_limit h v m H) hL⟩

#print axioms IE28.analytic_ray_partial_limit
#print axioms IE28.analytic_ray_identifies_coefficients

end
end IE28
