module

public import LogRank.WeaveWhole

/-! An unconditional fourth-power tradeoff for the two mask ranks and the sign twist. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Weave

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt
variable {s t c₀ d₀ ρ : ℝ}

variable [Fintype X] [Fintype Y]

theorem integer_room (hh : 0 < h) (hr : 4*(r+1)*h^2 ≤ k^4) :
    4*(r+1) ≤ (k/h+1)*(k/h+1)*k^2 := by
  have hk : k ≤ (k/h+1)*h := by
    have hx := Nat.div_add_mod k h
    have hy := Nat.mod_lt k hh
    rw [add_mul,one_mul,mul_comm _ h]
    omega
  apply Nat.le_of_mul_le_mul_right _ (pow_pos hh 2)
  apply hr.trans
  calc
    k^4 = k^2*k^2 := by ring
    _ ≤ ((k/h+1)*h)^2*k^2 := Nat.mul_le_mul_right _ (Nat.pow_le_pow_left hk 2)
    _ = _ := by ring

/-- The same budget controls both log widths and the balanced factorization.
The fourth-power condition is numerical only. -/
theorem uniform (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (hk : 4 ≤ k) (hp : 4*(r+1)*height (r+1)^2 ≤ k^4) :
    ProductRate.Cheap f k :=
  match_budget f hr hk (Nat.div_mul_le_self k (height (r+1)))
    (Nat.div_mul_le_self k (height (r+1))) (integer_room (height_pos _) hp)

end LogRank.Weave
