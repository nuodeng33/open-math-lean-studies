module

public import PolygonXC.SelectRows
import Mathlib.Data.Nat.Sqrt

/-!
# Square-root bound from the five-block estimate

Use blocks of length t, the integer square root of the number of rows. Each step
covers k disjoint blocks, decreasing the square root by at least k / 4. The fixed
cost of finding the blocks is absorbed into the constant of the bound.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace PolygonXC
namespace Selection

private lemma sqrt_upper (n : ℕ) : Real.sqrt n ≤ (n.sqrt : ℝ) + 1 := by
  apply Real.sqrt_le_iff.mpr
  refine ⟨by positivity, ?_⟩
  exact_mod_cast (Nat.lt_succ_sqrt' n).le

private lemma decrease {n q k : ℕ} (h : q + k * n.sqrt = n) (hp : 0 < n.sqrt) :
    (k : ℝ) ≤ 4 * (Real.sqrt n - Real.sqrt q) := by
  have hq : q ≤ n := by omega
  have hle : Real.sqrt q ≤ Real.sqrt n := Real.sqrt_le_sqrt (by exact_mod_cast hq)
  have hp' : (1 : ℝ) ≤ n.sqrt := by exact_mod_cast hp
  have hs : Real.sqrt n + Real.sqrt q ≤ 4 * (n.sqrt : ℝ) := by
    linarith only [hle, sqrt_upper n, hp']
  have hreal : (q : ℝ) + k * n.sqrt = n := by exact_mod_cast h
  have he : (k : ℝ) * n.sqrt =
      (Real.sqrt n - Real.sqrt q) * (Real.sqrt n + Real.sqrt q) := by
    nlinarith only [hreal, Real.sq_sqrt (show 0 ≤ (n : ℝ) by positivity),
      Real.sq_sqrt (show 0 ≤ (q : ℝ) by positivity)]
  apply le_of_mul_le_mul_right _ (show 0 < (n.sqrt : ℝ) by exact_mod_cast hp)
  rw [he]
  exact (mul_le_mul_of_nonneg_left hs (sub_nonneg.mpr hle)).trans_eq (by ring)

private lemma base {n : ℕ} (hn : n.sqrt < 524296) :
    (n : ℝ) ≤ 4194464 * Real.sqrt n := by
  have h : (n.sqrt : ℝ) + 1 ≤ 4194464 := by
    exact_mod_cast (show n.sqrt + 1 ≤ 4194464 by omega)
  calc
    (n : ℝ) = Real.sqrt n * Real.sqrt n := (Real.mul_self_sqrt (by positivity)).symm
    _ ≤ 4194464 * Real.sqrt n :=
      mul_le_mul_of_nonneg_right ((sqrt_upper n).trans h) (Real.sqrt_nonneg _)

/-- An explicit uniform coefficient. The recursion uses all lines supported by
the subchain, so the induction statement is independent of the original chain. -/
theorem explicit_bound
    (support : ∀ {n : ℕ} {x y : Fin n → ℝ}, Chain x y → ∃ s, Supports x y s)
    (hb : BlockBound) : ChainBound 4194464 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    intro x y hc
    by_cases hn : n.sqrt < 524296
    · exact ⟨n, base hn, trivial_width x y⟩
    let k := n.sqrt / 524296
    let m := n.sqrt - 2
    have hk : 0 < k := by unfold k; omega
    have ht : m + 2 = n.sqrt := by unfold m; omega
    have hp : 0 < n.sqrt := by omega
    have hcount : 8 * k * 65537 ≤ n.sqrt := by unfold k; omega
    have hpack : 8 * k * 65537 * (m + 2) ≤ n := by
      rw [ht]
      exact (Nat.mul_le_mul_right _ hcount).trans (Nat.sqrt_le n)
    obtain ⟨s, hs⟩ := support hc
    obtain ⟨b, hB⟩ := blocks x s (by decide) hpack
    obtain ⟨q, X, Y, he, hXY, restore⟩ := step hb hc hs hB
    rw [ht] at he
    have hq : q < n := by
      have := Nat.mul_pos hk hp
      omega
    obtain ⟨r, hr, hw⟩ := ih q hq X Y hXY
    refine ⟨_, ?_, restore r hw⟩
    have hcost : m + 2 + 12 * k + 12 ≤ 1048616 * k := by
      unfold k m
      omega
    have hcost' : ((m + 2 + 12 * k + 12 : ℕ) : ℝ) ≤ 1048616 * k := by
      exact_mod_cast hcost
    rw [Nat.cast_add]
    linarith only [hcost', hr, decrease he hp]

end Selection

theorem chainBound_of_blocks
    (support : ∀ {n : ℕ} {x y : Fin n → ℝ}, Chain x y → ∃ s, Supports x y s)
    (hb : BlockBound) : ∃ C, 0 < C ∧ ChainBound C :=
  ⟨4194464, by positivity, Selection.explicit_bound support hb⟩

end PolygonXC
