module

public import LogRank.FixedCliqueFailure

/-! For any fixed positive multiple of the binary logarithm,
a forbidden clique of that order is compatible with ranks whose
exponent beats every inverse power of the iterated logarithm. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

theorem quotient_height {C L : ℕ} (hC : 0 < C) :
    height L ≤ (C+2)*height (L/C) := by
  have he : L < (L/C+1)*C := (Nat.div_lt_iff_lt_mul hC).mp (Nat.lt_succ_self _)
  have ht := (height_mono he.le).trans (height_prod (Nat.succ_pos _) hC)
  have hc : height C ≤ C := Nat.log_lt_self _ hC.ne'
  have hm := height_succ (L/C)
  have hp := height_pos (L/C)
  have := Nat.le_mul_of_pos_right C hp
  rw [Nat.add_mul]
  omega

theorem logarithmic {C : ℕ} (hC : 0 < C) (a k : ℕ) :
    ∃ N₀ : ℕ, ∀ N : ℕ, N₀ ≤ N → ∃ g : Layer N, Function.swap g = g ∧
      (∀ i, g i i = true) ∧ (bitMatrix g).rank^(a*height (Nat.log 2 N)^k) ≤ N ∧
      ¬ Clique g (Nat.log 2 N/C) := by
  obtain ⟨d₀,h⟩ := graph_family (a*(C+2)^k) k
  refine ⟨2^(d₀*C),fun N hN => ?_⟩
  let L := Nat.log 2 N
  have hp : 0 < N := (Nat.two_pow_pos _).trans_le hN
  have hd : d₀ ≤ L/C := by
    apply (Nat.le_div_iff_mul_le hC).mpr
    have he := Nat.log_mono_right (b := 2) hN
    rwa [Nat.log_pow (by decide)] at he
  have he : 2^(L/C) ≤ N := (Nat.pow_le_pow_right (by decide : 0 < 2) (Nat.div_le_self _ _)).trans
    (Nat.pow_log_le_self _ hp.ne')
  obtain ⟨g,hs,hg,hr,hc⟩ := h (L/C) hd N he
  refine ⟨g,hs,hg,?_,hc⟩
  by_cases hz : (bitMatrix g).rank = 0
  · rw [hz]
    exact le_trans (Nat.pow_le_pow_left (by decide : 0 ≤ 1) _) (by rw [one_pow]; exact hp)
  have ht := Nat.mul_le_mul_left a (Nat.pow_le_pow_left (quotient_height (L := L) hC) k)
  rw [mul_pow,← Nat.mul_assoc a] at ht
  exact (Nat.pow_le_pow_right (Nat.pos_of_ne_zero hz) ht).trans hr

end LogRank.FourTree
