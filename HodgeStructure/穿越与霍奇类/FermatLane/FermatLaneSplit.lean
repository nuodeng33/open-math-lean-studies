import FermatLaneTests

namespace FermatLane

theorem split_into_two {x : Word} (h : x ∈ enlarged) :
    x ∈ base ∨ x - seed ∈ base := by
  obtain ⟨y,hy,z,hz,rfl⟩ := Submodule.mem_sup.mp h
  obtain ⟨m,rfl⟩ := Submodule.mem_span_singleton.mp hz
  have he := base.add_mem hy (modulo m)
  have hbit : m%2 = 0 ∨ m%2 = 1 := by omega
  rcases hbit with e|e
  · left; simpa only [e, zero_smul, sub_zero] using he
  · right; simpa only [e, one_smul, add_sub_assoc] using he

theorem exact_word {x : Word} (hx : Balanced x) : x ∈ base ∨ x - seed ∈ base :=
  split_into_two (balanced_enlarge hx)

theorem twice_all {x : Word} (hx : Balanced x) : x + x ∈ base := by
  rcases exact_word hx with h|h
  · exact base.add_mem h h
  · rw [show x+x = ((x-seed)+(x-seed))+(seed+seed) by abel]
    exact base.add_mem (base.add_mem h h) seed_twice

def flag (a : ℕ) : ℤ :=
  if [3, 8, 29, 47, 51, 52, 58, 59, 63, 81, 102, 107].contains (a%110)
  then 1 else 0

def parity (w : Word) : ℤ := evaluate flag w % 2

theorem flag_period (a : ℕ) : flag (a%110) = flag a := by simp only [flag,Nat.mod_mod]

theorem seed_odd : parity seed = 1 := by
  rw [parity,seed_eval]
  simp only [evaluate_at, flag_period]
  decide +kernel

end FermatLane
