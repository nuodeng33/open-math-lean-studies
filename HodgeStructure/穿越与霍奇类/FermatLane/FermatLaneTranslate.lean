import FermatLaneBound

namespace FermatLane

def mult (i : Fin 20) : ℕ := ([1,3,7,9,13,17,19,21,23,27,29,31,37,39,41,43,47,49,51,53] : List ℕ)[i.val]?.getD 0

def height (k a : ℕ) : ℤ :=
  if a%110 = 0 then 0 else (↑((k*(a%110)) % 110) : ℤ) - 55

def row (i : Fin 20) : Word →ₗ[ℤ] ℤ := evaluate (height (mult i))

theorem row_at (i : Fin 20) (a : ℕ) : row i (unit a) = height (mult i) a := by
  rw [row, evaluate_at]
  simp only [height, Nat.mod_mod]

theorem mult_ok (i : Fin 20) : Nat.gcd (mult i) 110 = 1 := by
  revert i
  decide +kernel

theorem hodge_seed : ∀ k : Fin 110, Nat.gcd k.val 110 = 1 →
    (1 * k.val) % 110 + (31 * k.val) % 110 + (81 * k.val) % 110 +
    (91 * k.val) % 110 + (71 * k.val) % 110 + (55 * k.val) % 110 = 330 := by
  decide +kernel

theorem alpha_zero (i : Fin 20) : alpha (height (mult i)) = 0 := by
  revert i
  decide +kernel

theorem reflect_units : ∀ i : Fin 20, ∀ j : Fin 54,
    pair (height (mult i)) (j.val+1) = 0 := by
  set_option maxHeartbeats 4000000 in decide +kernel

end FermatLane
