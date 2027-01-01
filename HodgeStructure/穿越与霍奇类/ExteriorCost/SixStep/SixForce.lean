import SixLine

namespace SixStep
variable {V R : Type*} [AddCommGroup V] [AddCommGroup R]
variable {A T W : V →+ V} {i : ℕ} {x y : V}

theorem force (hi : 0<i) (r : Read A R (4*i)) (s : Read A R (2*i-1))
    (hw : ∀ v,W (A v) = A (W v))
    (ht : ∀ v,T (A v) = A (T v)+A (W v))
    (hy : walk A (2*i) y=0)
    (h₁ : joint T r s x y (2*i+1) i)
    (h₂ : joint T r s x y i 0)
    (he : r.row (i-1) (W x) = s.row (i-1) (W y)) :
    r.row (i-1) (W x)=0 := by
  have a := compare r s hw ht hy (by omega) (by omega) (by omega) (by omega) h₁
  have b := compare r s hw ht hy (by omega) (by omega) (by omega) (by omega) h₂
  simp at b
  rw [← he,← b,show 2*i+1=i+(i+1) by omega,add_nsmul,succ_nsmul,
      add_assoc] at a
  have t := add_left_cancel (add_left_cancel a)
  exact add_left_cancel (t.trans (add_zero _).symm)

end SixStep
