import TridentRead
namespace Cross

def xi (s d : ℤ) (x y : Row) (z : Star) : ℤ :=
    mix s d false x z * divH s d y - divH s d x * mix s d false y z

def joined (s d : ℤ) (j : Bool) (x y : Row) (z : Star) : ℤ :=
    mix s d j x z * (-low s d j y) + low s d j x * mix s d j y z

theorem join_value (s d : ℤ) (j : Bool) (x y : Row) (z : Star) :
    joined s d j x y z = xi s d x y z := by
  unfold joined xi
  simp only [low_read, neg_neg]
  unfold mix
  simp only [iso_input]
  ring

theorem xi_scaled (s d : ℤ) (x y : Row) (z : Star) :
    s * xi s d x y z = phi s x z * divH s d y - divH s d x * phi s y z := by
  rw [← mix_read s d false x z, ← mix_read s d false y z, low_read, low_read]
  unfold xi
  ring

theorem join_scaled (s d : ℤ) (j : Bool) (x y : Row) (z : Star) :
    s * joined s d j x y z = phi s x z * divH s d y - divH s d x * phi s y z := by
  rw [join_value, xi_scaled]

end Cross
