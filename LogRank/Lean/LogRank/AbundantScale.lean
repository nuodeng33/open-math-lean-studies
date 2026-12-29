module

public import LogRank.AbundantBalance

/-! A square gain in the edit rate for a linear communication expense. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

def scale (s j : ℕ) := 2*(s/4^j+1)

theorem budget (s j : ℕ) : s+1 ≤ (s/4^j+1)*4^j := by
  have hm := Nat.mod_lt s (by positivity : 0 < 4^j)
  have hd := Nat.mod_add_div s (4^j)
  rw [add_mul,one_mul,mul_comm (s/4^j)]
  omega

theorem scale_upper (hj : 4^j ≤ s+1) : scale s j * 4^j ≤ 4*(s+1) := by
  have he := Nat.div_mul_le_self s (4^j)
  unfold scale
  rw [Nat.mul_assoc,add_mul,one_mul]
  omega

theorem edit_rate {u v : ℕ} (hj : 4^j ≤ s+1) (hu : 512*(s+1)*u ≤ 4^j*v) :
    128*scale s j*u ≤ v := by
  apply Nat.le_of_mul_le_mul_left _ (by positivity : 0 < 4^j)
  calc
    _ = 128*(scale s j * 4^j)*u := by ring
    _ ≤ 128*(4*(s+1))*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale_upper hj))
    _ = 512*(s+1)*u := by ring
    _ ≤ _ := hu

theorem lower_error {u v : ℕ} (hj : 4^j ≤ s+1)
    (hu : 2*v < v+2*(scale s j*u)) : 4^j*v < 8*(s+1)*u := by
  have hv : v < 2*(scale s j*u) := by omega
  calc
    _ < 4^j*(2*(scale s j*u)) := Nat.mul_lt_mul_of_pos_left hv (by positivity)
    _ = 2*(scale s j*4^j)*u := by ring
    _ ≤ 2*(4*(s+1))*u := Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ (scale_upper hj))
    _ = _ := by ring

end LogRank.Abundant
