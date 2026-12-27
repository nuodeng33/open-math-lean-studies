module

public import LogRank.RamseyCount

/-! Take the binary height of N and subtract the binary height of
that height before doubling. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.FourTree

open Finset Grid Signal LogRank.Positive
variable {n t m q N k u p d a : ℕ}

set_option synthInstance.maxSize 2048

variable {l : ℕ}

def halfSize (N : ℕ) := height N + 5 - height (height N)

theorem height_twice (hp : 0 < m) : 2*height m ≤ m+2 := by
  have hh := (twice_le_pow (Nat.log 2 m)).trans (Nat.pow_log_le_self _ hp.ne')
  unfold height
  omega

theorem halfSize_pos (N : ℕ) : 0 < halfSize N := by
  have := height_twice (height_pos N)
  unfold halfSize
  omega

theorem halfSize_price (N : ℕ) : 16*N < 2^halfSize N*(2*halfSize N) := by
  let h := height N
  have hh : 0 < h := height_pos _
  have ht := height_twice hh
  have h₁ : halfSize N + height h = h+5 := Nat.sub_add_cancel (show height h ≤ h+5 by omega)
  have h₂ : h ≤ 2*halfSize N := by omega
  have hp := CorrectionPower.height_dyadic hh
  apply lt_of_mul_lt_mul_right _ (Nat.zero_le (2^height h))
  calc
    _ ≤ 16*N*(2*h) := Nat.mul_le_mul_left _ hp
    _ = 32*N*h := by ring
    _ < 32*2^h*h := Nat.mul_lt_mul_of_pos_right
      (Nat.mul_lt_mul_of_pos_left (lt_two_height N) (by decide)) hh
    _ ≤ 32*2^h*(2*halfSize N) := Nat.mul_le_mul_left _ h₂
    _ = 2^halfSize N*(2*halfSize N)*2^height h := by
      rw [Nat.mul_right_comm (2^halfSize N),← pow_add,h₁,pow_add]
      ring

def homogeneousSize (N : ℕ) := 2 * halfSize N

theorem sample_graph (N : ℕ) (he : homogeneousSize N ≤ 3^n*u)
    (hq : alphabet n (homogeneousSize N) u ≤ q) :
    ∃ g : Layer N, Function.swap g = g ∧ (∀ i, g i i = true) ∧
      (bitMatrix g).rank ≤ 2*((7*q)^(2^n)+1)^2 ∧ ¬ mono g (homogeneousSize N) := by
  have hp : 0 < q := (alphabet_pos n u (by unfold homogeneousSize; have := halfSize_pos N; omega)).trans_le hq
  let _ : Nonempty (Fin q) := ⟨⟨0,hp⟩⟩
  obtain ⟨z,hz⟩ := two_color_sample he hq (subset_price (halfSize_pos N) (halfSize_price N))
  exact ⟨graph z,agree_symm _,agree_diag _,graph_rank z hp,hz⟩

end LogRank.FourTree
