import LoomHidden
namespace Sections
open Module Submodule
noncomputable section
variable {K : Type*} [Field K]

theorem deficit {u v n c d : ℕ} (ha : u+v<9*n) (h1 : u < 6*n) (h2 : v < 6*n)
    (h : 0<c+d) : c*u+d*v < 2*(c*(3*n)+d*(3*n))-min c d * (3*n) := by
  apply Nat.lt_sub_of_add_lt
  rcases Nat.le_total c d with hcd|hdc
  · rw [min_eq_left hcd]
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hcd
    by_cases hc : c = 0
    · subst c
      linarith [Nat.mul_lt_mul_of_pos_left h2 (show 0<w by omega)]
    · linarith [Nat.mul_lt_mul_of_pos_left ha (Nat.pos_of_ne_zero hc),
        Nat.mul_le_mul_left w h2.le]
  · rw [min_eq_right hdc]
    obtain ⟨w,rfl⟩ := Nat.exists_eq_add_of_le hdc
    by_cases hd : d=0
    · subst d
      linarith [Nat.mul_lt_mul_of_pos_left h1 (show 0<w by omega)]
    · linarith [Nat.mul_lt_mul_of_pos_left ha (Nat.pos_of_ne_zero hd),
        Nat.mul_le_mul_left w h1.le]

theorem missed {n i : ℕ} (hi : i<n) {c d : ℕ} (hc : 0<c+d) :
    c*(3*n+3*i+1) + d*(6*n-3*i-2) <
        2*(c*(3*n)+d*(3*n))-min c d*(3*n) := by
  apply deficit _ _ _ hc <;> omega

end
end Sections
