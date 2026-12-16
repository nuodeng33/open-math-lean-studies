import ParitySameSignLatchScalar

/-! Nonneutral same-sign no-chattering mechanism from a tilted potential.
    This is a scalar lemma; actual physical input bounds are separate. -/
noncomputable section
namespace MAIS.CoinLine.Parity.SingleTail
open Filter
open scoped Topology
set_option maxHeartbeats 400000

theorem tilted_no_mix {P Z C : ℕ → ℝ} {mix : ℕ → Prop}
    {gain loss cap trigger : ℝ}
    (hp : ∀ n, 0 < P n) (hg : 0 < gain) (hl : 0 < loss)
    (hc : 0 < cap) (ht : 0 < trigger)
    (hZ : Tendsto Z atTop (𝓝 0)) (hC : Tendsto C atTop (𝓝 0))
    (hCap : ∀ᶠ n in atTop, C n ≤ cap*P n)
    (hm : ∀ᶠ n in atTop, mix n → gain*P n ≤ Z (n+1)-Z n ∧ C (n+1)-C n ≤ cap*P n)
    (hn : ∀ ε > (0:ℝ), ∀ᶠ n in atTop, ¬mix n →
      -ε*P n ≤ Z (n+1)-Z n ∧ C (n+1)-C n ≤ -loss*P n)
    (hx : ∀ᶠ n in atTop, ¬mix n → mix (n+1) → trigger*P n ≤ Z n) :
    (∀ᶠ n in atTop, mix n) ∨ ∀ᶠ n in atTop, ¬mix n := by
  classical
  let d := min gain trigger / (2*cap)
  have hd : 0 < d := div_pos (lt_min hg ht) (by positivity)
  have hd0 : 0 < d*loss/2 := by positivity
  have hd1 : 2*cap*d = min gain trigger := by
    unfold d; field_simp
  have hdg : d*cap < gain := by linarith only [hd1,min_le_left gain trigger,hg]
  have hdt : d*cap < trigger := by linarith only [hd1,min_le_right gain trigger,ht]
  let W (n : ℕ) := Z n-d*C n
  have hW : Tendsto W atTop (𝓝 0) := by
    simpa only [W,mul_zero,sub_zero] using hZ.sub (hC.const_mul d)
  have hMono : ∀ᶠ n in atTop, W n ≤ W (n+1) := by
    filter_upwards [hm,hn (d*loss/2) hd0] with n hm hn
    by_cases h : mix n
    · obtain ⟨h₀,h₁⟩ := hm h
      have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
      have h₃ := mul_lt_mul_of_pos_right hdg (hp n)
      unfold W; nlinarith only [h₀,h₂,h₃]
    · obtain ⟨h₀,h₁⟩ := hn h
      have h₂ := mul_le_mul_of_nonneg_left h₁ hd.le
      have h₃ := mul_pos hd0 (hp n)
      unfold W; nlinarith only [h₀,h₂,h₃]
  obtain ⟨N,hN⟩ := eventually_atTop.mp (hMono.and (hCap.and hx))
  have hNo (n : ℕ) (hn : N≤n) : ¬mix n → ¬mix (n+1) := by
    intro h₀ h₁
    have h₁' := (hN n hn).2.2 h₀ h₁
    have h₂ := mul_le_mul_of_nonneg_left (hN n hn).2.1 hd.le
    have h₃ := mul_lt_mul_of_pos_right hdt (hp n)
    have h₄ : 0 < W n := by unfold W; nlinarith only [h₁',h₂,h₃]
    have hs : ∀ k ≥ n, W n ≤ W k := by
      intro k hk
      induction k,hk using Nat.le_induction with
      | base => exact le_rfl
      | succ k hk ih => exact ih.trans (hN k (hn.trans hk)).1
    obtain ⟨k,hk,ht⟩ := ((eventually_ge_atTop n).and (hW.eventually (gt_mem_nhds h₄))).exists
    exact ht.not_ge (hs k hk)
  by_cases H : ∀ n ≥ N, mix n
  · exact .inl (eventually_atTop.mpr ⟨N,H⟩)
  · push Not at H
    obtain ⟨n,hn,h₀⟩ := H
    right
    refine eventually_atTop.mpr ⟨n,fun k hk => ?_⟩
    induction k,hk using Nat.le_induction with
    | base => exact h₀
    | succ k hk ih => exact hNo k (hn.trans hk) ih

#print axioms tilted_no_mix
end MAIS.CoinLine.Parity.SingleTail

