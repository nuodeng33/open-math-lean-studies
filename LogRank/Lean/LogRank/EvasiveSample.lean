module

public import LogRank.EvasiveFailure
public import LogRank.SparseDirection

/-! Uniform rank retention across all short lengths costs only a linear number of density bits for a fixed relative loss. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Evasive

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {M : Matrix X Y ℝ} {a : Fin m → X} {g : ℕ}

open Sparse

def fee (g n : ℕ) := (n+1)*(g+2)

theorem sample_price (hk : 0 < k) (hkr : k ≤ r) (hr : r ≤ 2^n) (hg : 0 < g) :
    0 < k-retain g k ∧
    ((r+1)*(2^n)^k)*k^(k-retain g k) ≤ (2^fee g n)^(k-retain g k) := by
  let j := k-retain g k
  have hs : g*retain g k+k ≤ g*k := (le_retain hg).mp le_rfl
  have hj : k ≤ g*j := by unfold j;rw [Nat.mul_sub];omega
  have hh : 0 < j := Nat.pos_of_mul_pos_left (hk.trans_le hj)
  have ht : r+1 ≤ 2^(n+1) := by rw [pow_succ];omega
  have hx : 2^n ≤ (2:ℕ)^(n+1) := Nat.pow_le_pow_right (by decide) (by omega)
  refine ⟨hh,(Nat.mul_le_mul (Nat.mul_le_mul ht (Nat.pow_le_pow_left hx k))
    (Nat.pow_le_pow_left (show k ≤ 2^(n+1) from (hkr.trans hr).trans hx) j)).trans ?_⟩
  change 2^(n+1)*(2^(n+1))^k*(2^(n+1))^j ≤ (2^fee g n)^j
  rw [fee,pow_mul,← pow_succ',← pow_add,← pow_mul ((2:ℕ)^(n+1)) (g+2) j]
  exact Nat.pow_le_pow_right (by positivity) (by rw [add_mul];omega)

theorem dense_strip [Fintype X] [Nonempty X] [Fintype Y]
    (hr : r ≤ 2^n) (hg : 0 < g) (h : ¬ ∃ a : Fin (2^n) → X, Spread M r g a) :
    ∃ A : Finset X, Fintype.card X ≤ 2^fee g n*A.card ∧
      (M.submatrix (Subtype.val : A → X) id).rank ≤ retain g r := by
  obtain ⟨k,hk,hkr,S,hs,hS⟩ := failure h
  obtain ⟨hh,hc⟩ := sample_price hk hkr hr hg
  obtain ⟨A,ha,he⟩ := Sample.frequent_drop M hh S hs hc (by
    intro z hz
    have := (le_retain hg).mpr (hS z hz)
    omega)
  exact ⟨A,ha,he.trans ((by omega : k-(k-retain g k) ≤ retain g k).trans (retain_mono hkr))⟩

end LogRank.Evasive
