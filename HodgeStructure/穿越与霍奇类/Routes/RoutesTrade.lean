import RoutesTable

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

variable {c v : ℤ} {l : ℕ} {z : Row V}

theorem weight_product (a j : ℕ) :
    weight (f a) * weight (f j) = 2*weight (f (a+j)) := by
  rw [f_sum]
  unfold weight
  ring

theorem strict (lt : j < a) (lo : (j+1)/2 < e) (hi : e ≤ j) :
    let b := weight (f (a+e))
    let r := weight (f (a+(j+1)/2))
    let s := weight (f (max j e))
    r+s < b ∧ b < r*s := by
  dsimp only
  rw [max_eq_left hi,weight_product]
  have h := cost_le (by omega : j ≤ a+(j+1)/2)
  have w := cost_le (by omega : a+(j+1)/2+1 ≤ a+e)
  rw [factor25] at w
  have f0 := positive (f_ne (a+(j+1)/2))
  have u := cost_le (by omega : a+e ≤ a+(j+1)/2+j)
  omega

end Routes
