module

public import RankCompetition.NR01.ShadowWindows
public import RankCompetition.NR01.ShadowHidden

/-!
# A quantitative alternative to full visibility
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical

namespace RankCompetition.NR01.Odd.Cubic

open Gon

variable {n : ℕ}

open Slice

variable {r d : ℕ} {W : Submodule ℝ (Fin r → ℝ)} {b : Fin r → ℝ}

variable [NeZero n] {T : Submodule ℝ (Fin r → ℝ)}

/-- Missing vertices in a pair of simple complementary coordinate slices.
Only the two ranks and both counts enter this estimate. -/
theorem hidden_count (p : Pair n r) (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d)
    (h : SimpleSide p W d) (h' : SimpleSide p.flip T (r+1-d)) :
    n ≤ d * (Fintype.card (Points W p.base) - n) * (max d (r+1-d+1)+1) +
      (r+1-d) * (Fintype.card (Points T p.flip.base) - n) * (max (d+2) (r+1-d)+1) := by
  obtain ⟨F,_,hx,hy⟩ := restricted_pair p (by omega) (by omega) (by omega) h h'
  exact (F.quantitative hn hs hk hd hk').trans
    (Nat.add_le_add (Nat.mul_le_mul_right _ hx) (Nat.mul_le_mul_right _ hy))

/-- A coarser symmetric version, with one common factor for the total
number of points unselected in the two slices. -/
theorem hidden_density (p : Pair n r) (hn : 35 ≤ n) (hs : 2*(d+1) < n)
    (hk : 2*(r+1-d+1) < n) (hd : 2 ≤ d) (hk' : 2 ≤ r+1-d)
    (h : SimpleSide p W d) (h' : SimpleSide p.flip T (r+1-d)) :
    let m := max d (r+1-d)
    n ≤ m * (m+3) * ((Fintype.card (Points W p.base) - n) +
      (Fintype.card (Points T p.flip.base) - n)) := by
  dsimp only
  apply (hidden_count p hn hs hk hd hk' h h').trans
  rw [Nat.mul_add (max d (r+1-d) * (max d (r+1-d)+3))]
  apply Nat.add_le_add
  · rw [mul_right_comm d]
    exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_left _ _) (by omega))
  rw [mul_right_comm (r+1-d)]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul (le_max_right _ _) (by omega))

end RankCompetition.NR01.Odd.Cubic
