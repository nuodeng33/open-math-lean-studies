module

public import PolygonXC.Assemble
import Mathlib.Data.Nat.Sqrt

/-! An explicit bound for all strict chains, using five auxiliary coordinates
    per retained block and ten candidate blocks with eight padding rows per group. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC.Blocks

private lemma sqrt_upper (n : ℕ) : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (Nat.lt_succ_sqrt' n).le

private lemma decrease {n q k m : ℕ} (h : q + k * m = n)
    (hk : 5 ≤ k) (hm : 21 ≤ m)
    (hkn : n.sqrt + 1 ≤ 20 * k) (hmn : 5 * (n.sqrt + 1) ≤ 21 * m) :
    ((m + 5 * k + 1 : ℕ) : ℝ) ≤ 84 * (Real.sqrt n - Real.sqrt q) := by
  have hq : q ≤ n := by omega
  have hle : Real.sqrt q ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hn : 0 < n := by
    have hc := Nat.mul_pos (show 0 < k by omega) (show 0 < m by omega)
    omega
  have hx : Real.sqrt n ≤ 20 * (k : ℝ) :=
    (sqrt_upper n).trans (by exact_mod_cast hkn)
  have hy : 5 * Real.sqrt n ≤ 21 * (m : ℝ) :=
    (mul_le_mul_of_nonneg_left (sqrt_upper n) (by norm_num : (0 : ℝ) ≤ 5)).trans
      (by exact_mod_cast hmn)
  have hm' : (0 : ℝ) ≤ m := by positivity
  have hk' : (0 : ℝ) ≤ k := by positivity
  have h1 := mul_le_mul_of_nonneg_right hx hm'
  have h2 := mul_le_mul_of_nonneg_right hy hk'
  have h3 := mul_le_mul_of_nonneg_right (show (5 : ℝ) ≤ k by exact_mod_cast hk) hm'
  have hreal : (q : ℝ) + k * m = n := by exact_mod_cast h
  have he : (k : ℝ) * m = (Real.sqrt n - Real.sqrt q) * (Real.sqrt n + Real.sqrt q) := by
    nlinarith only [hreal, Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < Real.sqrt n + Real.sqrt q by positivity)
  calc
    _ ≤ ((m + 5 * k + 1 : ℕ) : ℝ) * (2 * Real.sqrt n) :=
      mul_le_mul_of_nonneg_left (by linarith only [hle]) (by positivity)
    _ ≤ 84 * ((k : ℝ) * m) := by
      push_cast
      linarith only [h1, h2, h3, hy, hm']
    _ = _ := by rw [he, mul_assoc]

private lemma base {n : ℕ} (hn : n.sqrt < 84) :
    (n : ℝ) ≤ 84 * Real.sqrt n := by
  have h : (n.sqrt : ℝ) + 1 ≤ 84 := by
    exact_mod_cast (show n.sqrt + 1 ≤ 84 by omega)
  calc
    (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ 84 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right ((sqrt_upper n).trans h) (Real.sqrt_nonneg _)

private lemma identity_width {n : ℕ} (x y : Fin n → ℝ) : Width (lowerSlack x y) n := by
  refine ⟨fun i k => if k = i then 1 else 0, ?_, fun l => ?_⟩
  · intro i k
    by_cases hki : k = i <;> simp [hki]
  · exact ⟨fun k => lowerSlack x y k l, l.2, fun i => by simp⟩

/-- Each step covers k disjoint blocks of M rows at cost M + 5k + 1.
    For t = floor(sqrt n), take k = floor(t/16) and M = floor(t/4). -/
theorem chain_bound : ChainBound 84 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hc
    by_cases hn : n.sqrt < 84
    · exact ⟨n, base hn, identity_width x y⟩
    let k := n.sqrt / 16
    let m := n.sqrt / 4 - 2
    have hk : 5 ≤ k := by unfold k; omega
    have hm : 21 ≤ m + 2 := by unfold m; omega
    have hkn : n.sqrt + 1 ≤ 20 * k := by unfold k; omega
    have hmn : 5 * (n.sqrt + 1) ≤ 21 * (m + 2) := by unfold m; omega
    have hlo : 16 * k ≤ n.sqrt := by unfold k; omega
    have hhi : 6 * (10 * (m + 2) + 8) ≤ 16 * n.sqrt := by unfold m; omega
    have hpack : 6 * k * (10 * (m + 2) + 8) ≤ n := by
      apply le_of_mul_le_mul_right _ (by decide : 0 < (16 : ℕ))
      calc
        _ = 16 * k * (6 * (10 * (m + 2) + 8)) := by ring
        _ ≤ n.sqrt * (16 * n.sqrt) := Nat.mul_le_mul hlo hhi
        _ = n.sqrt * n.sqrt * 16 := by ring
        _ ≤ n * 16 := Nat.mul_le_mul_right _ (Nat.sqrt_le n)
    obtain ⟨s, hs⟩ := hc.supports
    obtain ⟨b,hb⟩ := blocks x s hc.mono hs.1 hpack
    obtain ⟨q,X,Y,he,hXY,restore⟩ := step hc hs hb
    have hq : q < n := by
      have := Nat.mul_pos (show 0 < k by omega) (show 0 < m + 2 by omega)
      omega
    obtain ⟨r,hr,hw⟩ := ih q hq X Y hXY
    refine ⟨_, ?_, restore r hw⟩
    rw [Nat.cast_add]
    linarith only [hr, decrease he hk hm hkn hmn]

end PolygonXC.Blocks
