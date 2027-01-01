import FermatLaneSplit

namespace FermatLane

def unmarked : Submodule ℤ Word where
  carrier := {w | parity w = 0}
  zero_mem' := by simp [parity]
  add_mem' := by
    intro x y hx hy
    change parity x = 0 at hx
    change parity y = 0 at hy
    change parity (x+y) = 0
    unfold parity at *
    rw [map_add]
    omega
  smul_mem' := by
    intro c x hx
    change parity (c • x) = 0
    change parity x = 0 at hx
    unfold parity at *
    rw [map_smul, smul_eq_mul, Int.mul_emod, hx]
    simp

theorem pair_test : ∀ j : Fin 54, pair flag (j.val+1) % 2 = 0 := by decide +kernel
theorem double_test : ∀ j : Fin 54, dist flag 2 (j.val+1) % 2 = 0 := by decide +kernel
theorem quint_test : ∀ j : Fin 21, dist flag 5 (j.val+1) % 2 = 0 := by decide +kernel
theorem eleven_test : ∀ j : Fin 9, dist flag 11 (j.val+1) % 2 = 0 := by decide +kernel

theorem flag_rule {x : Word} (hx : Rule x) : parity x = 0 := by
  unfold parity
  cases hx with
  | origin => rw [evaluate_at]; decide +kernel
  | half => rw [evaluate_at]; decide +kernel
  | reflect j h1 h2 =>
    cases j with
    | zero => omega
    | succ j =>
      simp only [pair, map_add, evaluate_at, flag_period]
      exact pair_test ⟨j, by omega⟩
  | fibre p a hp ha hb =>
    rw [dist_map]
    simp only [evaluate_at, flag_period]
    cases a with
    | zero => omega
    | succ j =>
      rcases hp with rfl|rfl|rfl
      · exact double_test ⟨j, by omega⟩
      · exact quint_test ⟨j, by omega⟩
      · exact eleven_test ⟨j, by omega⟩

theorem unmarked_base : base ≤ unmarked :=
  Submodule.span_le.mpr (fun _ h => flag_rule h)

end FermatLane
