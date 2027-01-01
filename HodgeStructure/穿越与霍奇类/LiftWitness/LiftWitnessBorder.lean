import LiftWitnessExit

namespace LiftWitness

variable {H : ℕ → Type*} [∀ i, AddCommGroup (H i)]

def spike (l : ℕ) (v : H 1) : Coeffs H :=
  fun r w => if e : r = 1 then if w = 2*l-1 then (e.symm ▸ v) else 0 else 0

theorem at_spike (l : ℕ) (v : H 1) : spike l v 1 (2*l-1) = v := by
  simp [spike]

theorem before {l m : ℕ} (hl : 2 ≤ l) (hm : l ≤ m) (hs : m < 2*l-1) (v : H 1) :
    level m (spike l v) := by
  intro r w hp
  by_cases hr : r = 1
  · subst r
    have hw : w ≠ 2*l-1 := by
      intro e
      apply hp
      rw [e]
      exact between hm (by omega) (witness hl).1 (witness hl).2
    simp [spike,hw]
  · simp [spike,hr]

theorem sharp {l m : ℕ} (hl : 2 ≤ l) (hm : l ≤ m) {v : H 1} (hv : v ≠ 0) :
    (∀ y : Coeffs H, level m y → Flat (cut l y)) ↔ 2*l-1 ≤ m := by
  constructor
  · intro hs
    by_contra h
    have h0 := hs (spike l v) (before hl hm (by omega) v) 1 (by decide) (2*l-1)
    rw [cut,ite_eq_left (witness hl).1,at_spike] at h0
    exact hv h0
  · intro h y hy
    exact silent (by omega) y hy

end LiftWitness
