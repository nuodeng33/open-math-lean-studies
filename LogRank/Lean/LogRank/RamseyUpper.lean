module

public import LogRank.RamseyScale

/-! A Ramsey graph with a small real adjacency-plus-identity rank.
The excluded size includes the first two logarithmic terms. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

variable {l : ℕ}

theorem ramsey_graph (N : ℕ) :
    ∃ n, 0 < n ∧ homogeneousSize N ≤ width n ∧ width n ≤ 6*homogeneousSize N ∧
      ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
        (bitMatrix g).rank ≤ 2^(17*(n+1)*2^n) ∧ ¬ mono g (homogeneousSize N) := by
  obtain ⟨n,hn,ha,hb⟩ := fit_depth N
  obtain ⟨g,hs,hd,hr,hc⟩ := sample_graph N (n := n) (u := n+1) ha
    (alphabet_mono ha _ _)
  exact ⟨n,hn,ha,hb,g,hs,hd,hr.trans (agree_price hn),hc⟩

theorem scale_size (N : ℕ) : height N ≤ homogeneousSize N ∧
    homogeneousSize N ≤ 2*(Nat.log 2 N+6) := by
  have := height_twice (height_pos N)
  unfold homogeneousSize halfSize
  have he : height N = Nat.log 2 N+1 := rfl
  omega

theorem short_rank (hN : 2 ≤ N) (hw : width n ≤ 6*homogeneousSize N)
    {r : ℕ} (hr : r ≤ 2^(17*(n+1)*2^n)) : r^(3^n) ≤ N^(1428*2^n) := by
  have hz : 1 ≤ Nat.log 2 N := by
    have he := Nat.log_mono_right (b := 2) hN
    exact (show 1 ≤ Nat.log 2 2 by decide).trans he
  have he := (scale_size N).2
  have ht : 3^n*(n+1) ≤ 84*Nat.log 2 N := hw.trans (by omega)
  apply (Nat.pow_le_pow_left hr _).trans
  apply le_trans _ (Nat.pow_le_pow_left (Nat.pow_log_le_self 2 (by omega : N ≠ 0)) _)
  rw [← pow_mul,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  nlinarith only [Nat.mul_le_mul_right (17*2^n) ht]

theorem ramsey_gap (hN : 2 ≤ N) :
    ∃ n, 0 < n ∧ height N ≤ width n ∧ width n ≤ 6*homogeneousSize N ∧
      ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
        (bitMatrix g).rank^(3^n) ≤ N^(1428*2^n) ∧ ¬ mono g (homogeneousSize N) := by
  obtain ⟨n,hn,ha,hb,g,hs,hd,hr,hc⟩ := ramsey_graph N
  exact ⟨n,hn,(scale_size N).1.trans ha,hb,g,hs,hd,short_rank hN hb hr,hc⟩

end LogRank.FourTree
