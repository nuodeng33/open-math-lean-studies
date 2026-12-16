import ParityPath

/-! Squared displacement over a run. The charge to the correct gates is
    their *actual positive readout increment*; no new large-gate subclock
    is needed. D is the reciprocal cut, N an earlier flight distance. -/
noncomputable section
namespace MAIS.CoinLine.Parity
open Mixed Finset Filter Real
open scoped Topology

theorem jet_lit (U : Hidden) (S : State) :
    (∑ i : Site, jet S U i) = ∑ i ∈ live L (u S), flow S i * g U i := by
  unfold live MAIS.O8PureMask.active
  rw [sum_filter]
  apply sum_congr rfl
  intro i _
  unfold jet
  rw [mul_ite,mul_zero]

theorem step_dist (η : ℝ) (S : State) (U : Hidden) :
    let V := u (update L eps η S)
    size (V-U) - size (u S-U) = size (V-u S) + 2*(η*a S*
      ∑ i ∈ live L (u S), flow S i * g (u S-U) i) := by
  intro V
  rw [←jet_lit,←jet_step]
  change size (V-U) - size (u S-U) =
    size (V-u S) + 2*(dot (u S-U) V-dot (u S-U) (u S))
  simp only [size,dot,Prod.fst_sub,Prod.snd_sub]
  ring

variable {η s M D W N T : ℝ} {X S : State}
attribute [local irreducible] live

theorem step_term (he : 0 < η) (hD : 0 < D) (hm : 0 < M) (hw : 0 ≤ W) (hn : 0 ≤ N)
    (ht : 0 ≤ T) (hc : Capped s X W) (ha : Align s S) (hb : |a S| ≤ M)
    (i : Site) (hi : i ∈ live L (u S))
    (h1 : -(2000000*N) ≤ g (u X) i) (h2 : |g (u S) i - g (u X) i| ≤ 2000000*T) :
    η*a S*(flow S i*g (u S-u X) i) ≤
      (M/D+W+2000000*N)*(η*|a S| * β S i) + (2000000*T*D)*(η*good s S i) := by
  have hr := β_pos S i
  have hp : 0 ≤ (M/D+W+2000000*N)*(η*|a S| * β S i) := by positivity
  have hq : 0 ≤ (2000000*T*D)*(η*good s S i) :=
    mul_nonneg (by positivity) (mul_nonneg he.le (good_nn s S i hi))
  have hf : η*a S*(flow S i*g (u S-u X) i) =
      (s*label i)*(g (u S) i-g (u X) i)*(η*|a S| * β S i) := by
    rw [show g (u S-u X) i = g (u S) i-g (u X) i by
      simp only [g,gate,Prod.fst_sub,Prod.snd_sub];ring]
    conv_lhs => rw [ha.2]
    unfold flow β
    ring
  rw [hf]
  rcases ha.1.by_site i with h|h
  · rw [h,one_mul]
    by_cases hz : g (u S) i ≤ M/D
    · apply le_trans _ (le_add_of_nonneg_right hq)
      exact mul_le_mul_of_nonneg_right (by linarith) (by positivity)
    · apply le_trans _ (le_add_of_nonneg_left hp)
      rw [good,if_pos h]
      have hv : M ≤ D*g (u S) i := by rw [mul_comm];exact ((div_lt_iff₀ hD).mp (lt_of_not_ge hz)).le
      apply le_trans (mul_le_mul_of_nonneg_right (abs_le.mp h2).2 (by positivity))
      linarith [mul_le_mul_of_nonneg_left (hb.trans hv) (show 0 ≤ T*η*β S i by positivity)]
  · rw [h]
    apply le_trans _ (le_add_of_nonneg_right hq)
    exact mul_le_mul_of_nonneg_right
      (by linarith [hc i h,gate_pos (S:=S) (i:=i) hi,div_pos hm hD]) (by positivity)

theorem step_bound (he : 0 < η) (hD : 0 < D) (hm : 0 < M) (hw : 0 ≤ W) (hn : 0 ≤ N)
    (ht : 0 ≤ T) (hc : Capped s X W) (ha : Align s S) (hb : |a S| ≤ M)
    (h1 : ∀ i ∈ live L (u S), -(2000000*N) ≤ g (u X) i)
    (h2 : ∀ i : Site, |g (u S) i - g (u X) i| ≤ 2000000*T) :
    size (u (update L eps η S)-u X) - size (u S-u X) ≤
      (3000000*η*M+2*(M/D+W+2000000*N))*τ η S + (4000000*T*D)*(η*P s S) := by
  have h := sum_le_sum (s:=live L (u S)) (fun i hi =>
    step_term he hD hm hw hn ht hc ha hb i hi (h1 i hi) (h2 i))
  rw [sum_add_distrib] at h
  have hh := size_cap he S
  have hh' := mul_le_mul_of_nonneg_right (τ_le he hb) (τ_nn he S)
  rw [step_dist]
  simp only [←mul_sum] at h
  change η*a S*(∑ i ∈ live L (u S), flow S i*g (u S-u X) i) ≤
    (M/D+W+2000000*N)*τ η S + 2000000*T*D*(η*P s S) at h
  linarith only [hh,hh',h]

end MAIS.CoinLine.Parity
