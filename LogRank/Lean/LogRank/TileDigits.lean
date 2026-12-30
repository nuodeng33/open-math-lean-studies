module

public import LogRank.TileDigitsBuild

/-! Counts of lattice points from upper bounds on atoms of binary sums.
The radius is controlled for every point, without a tail estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset
open scoped Classical

variable {E G X : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [AddCommGroup G] [Fintype G] [Fintype X] {L : Submodule ℤ E} {R : ℝ}

/-- The offset construction retains the full product of the digit counts. -/
theorem digits_strong (π : L →+ G) (hG : ∀ u : G, u+u=0)
    (p : Spread.Law X) (x : X → L) (hx : ∀ i, ‖(x i:E)‖ ≤ R)
    (a : ℕ → ℕ) (d : ℕ → ℝ) (m : ℕ)
    (hd : ∀ j < m, ∀ u : G, (∑ z : Fin (a j) → G,
      if ∑ i, z i = u then ∏ i, (Spread.law p (fun i => π (x i))).val (z i)
      else 0) ≤ Real.exp (-d j)) :
    ∃ S : Finset E, Real.exp (∑ j ∈ range m, d j) ≤ (S.card:ℝ) ∧
      ∀ y ∈ S, y ∈ L ∧ ‖y‖^2 ≤ R^2/4 * (4:ℝ)^m * ∑ j ∈ range m, (a j:ℝ)/4^j := by
  simpa only [zero_add,norm_zero,zero_pow (by decide : 2 ≠ 0)] using
    (digit_packing π hG p x hx a d m hd).points 0

theorem digits (π : L →+ G) (hG : ∀ u : G, u+u=0)
    (p : Spread.Law X) (x : X → L) (hR : 0 < R) (hx : ∀ i, ‖(x i:E)‖ ≤ R)
    (a : ℕ → ℕ) (d : ℕ → ℝ) (m : ℕ)
    (hd : ∀ j < m, ∀ u : G, (∑ z : Fin (a j) → G,
      if ∑ i, z i = u then ∏ i, (Spread.law p (fun i => π (x i))).val (z i)
      else 0) ≤ Real.exp (-d j)) :
    ∃ S : Finset E, Real.exp (∑ j ∈ range m, d j) ≤ 2*(S.card:ℝ) ∧
      ∀ y ∈ S, y ∈ L ∧ ‖y‖^2 ≤ 2*R^2 * (4:ℝ)^m * ∑ j ∈ range m, (a j:ℝ)/4^j := by
  obtain ⟨S,hs,h⟩ := digits_strong π hG p x hx a d m hd
  refine ⟨S,hs.trans (le_mul_of_one_le_left (Nat.cast_nonneg _) (by norm_num)),?_⟩
  intro y hy
  obtain ⟨hl,hb⟩ := h y hy
  refine ⟨hl,hb.trans ?_⟩
  have hh : R^2/4 ≤ 2*R^2 := by linarith only [sq_pos_of_pos hR]
  exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hh (by positivity))
    (sum_nonneg fun _ _ => by positivity)

end LogRank.Tile
