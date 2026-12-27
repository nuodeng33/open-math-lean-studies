module

public import LogRank.AdaptiveCost

/-! One family simultaneously witnesses the menu separation and
the cost of simulating a large test by small-rank questions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Queries

open LogRankConjecture
variable {X Y : Type} {d m n s r k t : ℕ} {f : X → Y → Bool}

open Grid FourTree

theorem separation :
    ∃ k₀ : ℕ, ∀ k : ℕ, k₀ ≤ k →
      ∃ g : Layer (order k), Function.swap g = g ∧ (∀ i, g i i = true) ∧
        (bitMatrix g).rank ≤ 2^(k^8) ∧ ¬ mono g (homogeneousSize (order k)) ∧
        Via (2^(k^8)) 1 g ∧ Via 1 (k^12+2) g ∧
        (∀ d : ℕ, Via (k^6) d g → k^9 ≤ 3200512*d) ∧
        MenuSeparation g (homogeneousSize (order k)) ∧
        PriceGap g (homogeneousSize (order k)) := by
  obtain ⟨N₀,h⟩ := competition (by decide : 0 < 3) (by decide : 2^3*3^1 < 3^3)
  refine ⟨N₀+2,fun k hk => ?_⟩
  have h₂ : 2 ≤ k := by omega
  have hu : N₀ ≤ order k := by
    apply (show N₀ ≤ k by omega).trans
    apply (Nat.le_self_pow (by decide : 12 ≠ 0) k).trans
    exact (Nat.lt_two_pow_self).le
  obtain ⟨a,ha,g,hs,hd,hr,hm,⟨hc,hl⟩,hm₁,hm₂⟩ := h (order k) hu
  rw [pow_one] at ha
  have hx := high_rank h₂ ha hr
  rw [order_height] at hl
  exact ⟨g,hs,hd,hx,hm,single hx,of_protocol ((computes_iff g).mpr hl) (by decide),
    fun _ he => questions_lower h₂ hc he,hm₁,hm₂⟩

end LogRank.Queries
