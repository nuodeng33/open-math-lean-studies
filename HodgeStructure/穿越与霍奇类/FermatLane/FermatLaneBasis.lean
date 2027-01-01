import FermatLaneRules

namespace FermatLane

variable {A : Type*} [AddCommGroup A]

variable {v : ℕ → A} (h : Laws v)
include h

theorem mirror {j k : ℕ} (e : j+k=110) (hj : 0 < j) (h1 : j<55) :
    v k = -v j := by
  have hp := h.reflect j hj h1
  rw [pair, show 110-j=k by omega] at hp
  exact eq_neg_of_add_eq_zero_right hp

theorem odd_shift {j : ℕ} (hj : 0 < j) (h1 : j < 55) :
    v j = v (2*j) + v (55-j) := by
  have a := h.fibre 2 j (by decide) hj h1
  have eq : v (55-j) + v (j+55) = 0 := by
    rw [mirror h (j:=55-j) (k:=j+55) (by omega) (by omega) (by omega), add_neg_cancel]
  change v (2*j) - (v (j+0*(110/2)) + (v (j+1*(110/2)) + 0)) = 0 at a
  simp only [Nat.reduceDiv, zero_mul, one_mul, add_zero] at a
  rw [sub_eq_zero.mp a, add_assoc, add_comm (v (j+55)), eq, add_zero]

end FermatLane
