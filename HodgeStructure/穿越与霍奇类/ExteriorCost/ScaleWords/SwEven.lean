import SwStep

namespace ScaleWords

variable {K V : Type} [Field K] [AddCommGroup V] [Module K V]
variable {F : Submodule K (Module.End K V)}
variable {S T : Set (Module.End K V)} {x y : Module.End K V}

theorem even_left [CharZero K] (r : Rules S T F) (u : x ∈ S) (k : ℕ) :
    x^(2*k) ∈ F := by
  induction k with
  | zero => rw [Nat.mul_zero,pow_zero]; exact r.init
  | succ k ih =>
    apply close_one r.right
    intro y v
    have q : x^(2*k)*y^0 ∈ F := by rw [pow_zero,mul_one]; exact ih
    have p := plus r u v (plus r u v q)
    rw [show 2*(k+1)=2*k+1+1 by omega,← pow_two]
    exact p

theorem pair [CharZero K] (r : Rules S T F) (u : x ∈ S) (v : y ∈ T)
    (i j : ℕ) (e : (i+j)%2=0) : x^i*y^j ∈ F := by
  induction i generalizing j with
  | zero =>
    rw [pow_zero,one_mul]
    convert even_left (flip r) v (j/2) using 2
    omega
  | succ i ih =>
    cases j with
    | zero =>
      rw [pow_zero,mul_one]
      convert even_left r u ((i+1)/2) using 2
      omega
    | succ j => exact plus r u v (ih j (by omega))

end ScaleWords
