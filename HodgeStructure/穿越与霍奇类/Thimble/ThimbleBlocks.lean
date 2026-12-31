import ThimbleSplit
import Mathlib.Data.Finset.Interval
import Mathlib.Order.Interval.Finset.Nat
import Mathlib.Data.ZMod.Basic

namespace Thimble

/-- In half degree j, any ordinary center contributes a free column for
each 1 ≤ i ≤ j with j-i < p. A weighted center contributes a torsion
column instead when j-i ≥ p. -/
def freeCols (p j : ℕ) := (Finset.Icc 1 j).filter (fun i => j-i < p)
def torsCols (p j : ℕ) := (Finset.Icc 1 j).filter (fun i => p ≤ j-i)

theorem ordinary_top (n : ℕ) :
    freeCols n n = Finset.Icc 1 n := by
  ext i
  simp only [freeCols,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem weighted_top {n : ℕ} (hn : 2 ≤ n) :
    freeCols (n-1) n = Finset.Icc 2 n := by
  ext i
  simp only [freeCols,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem weighted_torsion {n : ℕ} (hn : 2 ≤ n) :
    torsCols (n-1) n = {1} := by
  ext i
  simp only [torsCols,Finset.mem_filter,Finset.mem_Icc,Finset.mem_singleton]
  omega

theorem low_free {n p : ℕ} (h : n-1 ≤ p) :
    freeCols p (n-1) = Finset.Icc 1 (n-1) := by
  ext i
  simp only [freeCols,Finset.mem_filter,Finset.mem_Icc]
  omega

theorem low_torsion {n p : ℕ} (h : n-1 ≤ p) :
    torsCols p (n-1) = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hmem
  rw [torsCols,Finset.mem_filter,Finset.mem_Icc] at hmem
  omega

theorem ordinary_torsion (n : ℕ) : torsCols n n = ∅ := by
  apply Finset.eq_empty_of_forall_notMem
  intro i hmem
  rw [torsCols,Finset.mem_filter,Finset.mem_Icc] at hmem
  omega

def freeTotal (n r s j : ℕ) :=
  1 + r * (freeCols n j).card + s * (freeCols (n-1) j).card

theorem betti_table {n : ℕ} (hn : 2 ≤ n) (r s : ℕ) :
    freeTotal n r s n = freeTotal n r s (n-1) + r := by
  unfold freeTotal
  rw [ordinary_top,weighted_top hn,low_free (Nat.sub_le n 1),low_free le_rfl]
  simp only [Nat.card_Icc]
  rw [show n+1-2=n-1 by omega,show n-1+1-1=n-1 by omega,show n+1-1=n-1+1 by omega]
  rw [Nat.mul_add,Nat.mul_one]
  omega

theorem torsion_table {n : ℕ} (hn : 2 ≤ n) :
    ((torsCols n n).card,(torsCols (n-1) n).card,
     (torsCols n (n-1)).card,(torsCols (n-1) (n-1)).card) = (0,1,0,0) := by
  rw [ordinary_torsion,weighted_torsion hn,low_torsion (Nat.sub_le n 1),low_torsion le_rfl]
  simp

end Thimble
