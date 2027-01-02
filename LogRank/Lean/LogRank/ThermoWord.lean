module

public import LogRank.ThermoLayer

/-! A logarithmic factor for the weighted family, independent of spectral width. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Thermo

open Real Finset Square Square.Fast Square.Fast.Brook
open scoped Classical
variable {I J V : Type} [Fintype I] [Fintype J] [Fintype V]
    {d h m : ℕ} {C : ℝ} {q : FieldOf I}
    {T : Matrix I (V × Tape I h) ℝ} {ρ g : I → ℝ} {κ : V → ℝ}

theorem low_le (hc : 0 < C) (ht : Cost T C) (hr : Turns T ρ κ C)
    (hρ : ∀ i, 0 ≤ ρ i) (hg : ∀ i, ρ i ≤ 512*g i)
    (hk : ∀ v, 0 ≤ κ v) (hk' : ∀ v, κ v ≤ 1)
    (hh : 1 ≤ h) (hd : h ≤ d) (hq : Within d q)
    {a : ℝ} (ha : 0 < a) (ha' : a ≤ 1) (hm : a*d ≤ 2^m) :
    price d κ (mask (low ρ a) univ T) q ≤ ((m:ℝ)+1)^2*reserve d h C g q := by
  have hn : 0 ≤ load d g q := nonneg_load hρ hg
  have hs (r : ℝ) : ∀ i ∈ low ρ r, ρ i < r := fun _ hi => (mem_filter.mp hi).2
  induction m generalizing a with
  | zero =>
    rw [pow_zero] at hm
    simp only [Nat.cast_zero,zero_add,one_pow,one_mul]
    exact shell_le hc ht hr hn hk' hh hd hq ha ha' (hs a)
      (final_charge hn hq ha.le hm _)
  | succ m ih =>
    rw [split_low T ρ ha.le,Nat.cast_succ]
    apply price_step hk (by positivity)
    · have hlo : ∀ i ∈ strip ρ a, a/2 ≤ ρ i := fun _ hi => (mem_filter.mp hi).2.1
      have hhi : ∀ i ∈ strip ρ a, ρ i < a := fun _ hi => (mem_filter.mp hi).2.2
      exact shell_le hc ht hr hn hk' hh hd hq ha ha' hhi (layer_charge hρ hg hlo)
    · rw [pow_succ] at hm
      exact ih (by positivity) (by linarith only [ha']) (by linarith only [hm])

theorem emit_le (hc : 0 < C) (ht : Cost T C) (hr : Turns T ρ κ C)
    (hρ : ∀ i, 0 ≤ ρ i) (hg : ∀ i, ρ i ≤ 512 * g i)
    (hk : ∀ v, 0 ≤ κ v) (hk' : ∀ v, κ v ≤ 1)
    (hh : 1 ≤ h) (hd : h ≤ d) (hm : d ≤ 2^m) (hq : Within d q) :
    (∑ v, κ v * sqMean (d+h) (emitWord T q v)) ≤
      (2^12 * ((m:ℝ)+2)^2) * (C * (8^h*(d:ℝ)^h)) * (sqMean d q + load d g q) := by
  let S := univ.filter fun i => 1 ≤ ρ i
  have hu : T = mask S univ T + mask (low ρ 1) univ T := by
    ext i j
    by_cases hi : 1 ≤ ρ i
    · simp [mask,S,low,hi,not_lt.mpr hi]
    simp [mask,S,low,hi,not_le.mp hi]
  have hi : ∀ i ∈ S, 1/2 ≤ ρ i := by
    intro i hi
    exact (show (1:ℝ)/2 ≤ 1 by norm_num).trans (mem_filter.mp hi).2
  have hx := first_le hc ht (nonneg_load hρ hg) hk' hd hq (layer_charge hρ hg hi)
  have hm' : 1*(d:ℝ) ≤ 2^m := by rw [one_mul]; exact_mod_cast hm
  have hy := low_le hc ht hr hρ hg hk hk' hh hd hq zero_lt_one le_rfl hm'
  have hz := price_step hk (by positivity) hx hy
  rw [← hu,reserve] at hz
  exact hz.trans_eq (by ring)

end LogRank.Thermo
