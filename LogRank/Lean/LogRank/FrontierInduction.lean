module

public import LogRank.FrontierCharge

/-! Induction on the actual rank at fixed sample size. Both price classes can vary throughout the recursion. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

omit [Fintype Y] in
theorem at_end (hk : k ≤ 2^n) (hh : detCommComplexity f ≤ endCost n) : Bound f n k := by
  have hd : (detCommComplexity f:ℝ) ≤ endCost n := by exact_mod_cast hh
  unfold Bound
  linarith only [pot_pos hk,hd]

theorem descent (he : Earlier n (commMatrix f).rank) (hx : Short X n) (hy : Short Y n)
    (hs : Savings f n) (hn : 0 < n) : Bound f n (commMatrix f).rank := by
  have hm := hs.small hn
  have hk : (commMatrix f).rank ≤ 2^n := by omega
  by_cases hb : (commMatrix f).rank ≤ base n
  · exact at_end hk ((hs.avoid.bound hn).1.trans (cheap hk hb))
  by_cases hd : detCommComplexity f ≤ endCost n
  · exact at_end hk hd
  have hq := fee_small n
  let d := detCommComplexity f-(3*width n+1)
  have h₁ : d+3*width n < detCommComplexity f := by unfold d;omega
  have h₂ : d+3*width n < detCommComplexity (Function.swap f) := by rwa [swap_cost]
  have h₃ : detCommComplexity f ≤ d+3*width n+1 := by unfold d;omega
  rcases down hs hn (by omega) (not_wide hx h₁) (not_wide hy h₂) with hh|hh
  · exact hh.charge he hx hy hs hk h₃
  have ht := hh.charge he hy hx hs.flip hk (by rwa [swap_cost])
  unfold Bound at ht
  rw [swap_cost] at ht
  exact ht

theorem short_bound (hx : Short X n) (hy : Short Y n) (hs : Savings f n) (hn : 0 < n) :
    Bound f n (commMatrix f).rank := by
  suffices h : ∀ k, Earlier n k from
    h ((commMatrix f).rank+1) f hx hy hs (Nat.lt_succ_self _)
  intro k
  induction k with
  | zero => intro I J _ _ g _ _ _ hh;omega
  | succ k ih =>
    intro I J _ _ g hi hj hg hq
    apply descent _ hi hj hg hn
    intro A B _ _ F ha hb hf hr
    exact ih F ha hb hf (by omega)

end LogRank.Frontier
