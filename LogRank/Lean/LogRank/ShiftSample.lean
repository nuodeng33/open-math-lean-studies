module

public import LogRank.ShiftDescribe
public import LogRank.ShiftCost

/-! Rank-sensitive binomial bounds for fixed differences and genuine binary polynomials. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {f : X → Y → Bool}

theorem sampled_rows [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i)) (hd : FixedDegree T d f) :
    profiles f ≤ 2 ^ bits (2 * height (commMatrix f).rank + d) d := by
  have h : (Paths.signed f).rank ≤ 2 ^ height (commMatrix f).rank :=
    (Paths.signed_rank _).trans (Nat.succ_le_of_lt (lt_two_height _))
  obtain ⟨L,y,hl,he⟩ := exact_grid ht hb hd h
  simpa only [hl] using count_grid L y hd he

theorem sampled_protocol [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hb : ∀ i, Function.Bijective (T i)) (hd : FixedDegree T d f) :
    detCommComplexity f ≤ bits (2 * height (commMatrix f).rank + d) d + 1 :=
  (computes_row_count f (sampled_rows ht hb hd)).cost_le

variable {σ : Type} [Fintype σ] {g : X → (σ → ZMod 2) → Bool}

/-- In the polynomial case a full grid of just 2h+d directions suffices,
with label length given by the truncated binomial sum. -/
theorem binary_count (hg : PolynomialRows d g) :
    profiles g ≤ 2 ^ (∑ j ∈ range (d+1), (2 * height (commMatrix g).rank + d).choose j) :=
  sampled_rows addition (fun t => (Equiv.addRight t).bijective) (degree_binary hg)

theorem binary_binomial (hg : PolynomialRows d g) :
    detCommComplexity g ≤ (∑ j ∈ range (d+1), (2 * height (commMatrix g).rank + d).choose j) + 1 :=
  (computes_row_count g (binary_count hg)).cost_le

theorem binary_power (hg : PolynomialRows d g) :
    detCommComplexity g ≤ (2 * height (commMatrix g).rank + d + 1)^d + 1 :=
  (binary_binomial hg).trans (Nat.add_le_add_right (bits_le _ _) _)

end LogRank.Translates
