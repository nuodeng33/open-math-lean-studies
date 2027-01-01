import QuadricSplitLast

namespace QuadricSplit

variable {R : Type*} [Ring R] {ι x y z : R}

/-- The three coefficients of the equation after adjoining the normal parameter.
The order-two quotient has no condition on the quadratic coefficient. -/
def squareThrough (m : ℕ) (a z t : R) :=
  a*a = t ∧ a*z + z*a = 0 ∧ (3 ≤ m → z*z = 1)

theorem order_two (a z t : R) :
    squareThrough 2 a z t ↔ a*a = t ∧ Anti a z := by
  simp only [squareThrough,Anti,show ¬3 ≤ (2:ℕ) by decide,false_implies,and_true]
  exact and_congr_right fun _ => add_eq_zero_iff_eq_neg

theorem next_square {m : ℕ} (hm : 3 ≤ m) (hs : squareThrough m x z y) :
    z*z = 1 :=
  hs.2.2 hm

theorem all_orders {m : ℕ} (hm : 3 ≤ m) (hs : squareThrough m x z y) (j : ℕ) :
    squareThrough j x z y :=
  ⟨hs.1,hs.2.1,fun _ => next_square hm hs⟩

theorem polarize (hx : x*x=1) (hy : y*y=1)
    (h : (x+y)*(x+y)=1+1) : Anti x y := by
  rw [add_mul,mul_add,mul_add,hx,hy] at h
  apply eq_neg_of_add_eq_zero_left
  exact add_left_cancel (a:=1+1) (by
    calc
      _ = (1 + x*y) + (y*x + 1) := by abel
      _ = _ := by rw [h,add_zero])

theorem scaling_two {L : List R} (hi : ScalarI ι) (f : Frame L)
    (h : ∀ a, Commute x a) {w : R} (hw : w ∈ L) :
    squareThrough 2 w (volume ι L * x) 1 := by
  rw [order_two]
  exact ⟨first_square f hw,anti_right (volume_anti hi f hw) (h w).symm⟩

theorem scaling_third {L : List R} (hi : ScalarI ι) (f : Frame L)
    (h : ∀ a, Commute x a) {w : R} (hw : w ∈ L) :
    squareThrough 3 w (volume ι L * x) 1 ↔ x*x=1 := by
  obtain ⟨hs,ha,_⟩ := scaling_two hi f h hw
  have he : volume ι L * x * (volume ι L * x) = x*x := by
    rw [←mul_assoc,mul_assoc _ x (volume ι L),(h _).eq,
      ←mul_assoc,volume_square hi f,one_mul]
  simp [squareThrough,hs,ha,he]

end QuadricSplit
