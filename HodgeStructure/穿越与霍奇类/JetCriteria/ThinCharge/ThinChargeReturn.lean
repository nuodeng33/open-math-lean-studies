import ThinChargeMain
import ThinChargeNegative

/-! At a minimum the even stabilizer is closed under the adjoint.
Here the resulting commutation with L is the explicit hypothesis.
No conclusion about the existence of the odd direction is assumed. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge.Packet

variable {X : Type} [Fintype X] [DecidableEq X]
  {D E T L a b : Matrix X X ℂ} {u : X → ℤ} {l r d : ℤ}

theorem adjoint_test (hard : Lef u d L) (ht : Moves u u T l) (hl : 0 < l)
    (ha : Moves u u a 0) (hb : Moves u u b 0)
    (ab : a*b = 1) (ba : b*a = 1)
    (back : Commute (b*(a*T*b)ᴴ*a) L) : T = 0 := by
  have s : Moves u u (b*(a*T*b)ᴴ*a) (-l) := by
    simpa only [zero_add, add_zero] using (hb.mul ((ha.mul ht).mul hb).adj).mul ha
  have z := no_negative hard s (by omega) back
  have k : (a*T*b)ᴴ = 0 := by
    calc
      _ = a * (b*(a*T*b)ᴴ*a) * b := by
        rw [← Matrix.mul_assoc a (b*_),
          ← Matrix.mul_assoc a b, ab, Matrix.one_mul, Matrix.mul_assoc _ a b, ab, Matrix.mul_one]
      _ = 0 := by rw [z, Matrix.mul_zero, Matrix.zero_mul]
  have y : a*T*b = 0 := by
    simpa only [conjTranspose_conjTranspose, conjTranspose_zero] using
      congrArg Matrix.conjTranspose k
  calc
    _ = b * (a*T*b) * a := by
      rw [← Matrix.mul_assoc b (a*_),
        ← Matrix.mul_assoc b a, ba, Matrix.one_mul, Matrix.mul_assoc, ba, Matrix.mul_one]
    _ = 0 := by rw [y, Matrix.mul_zero, Matrix.zero_mul]

theorem pair_odd (hard : Lef u d L) (hd : Moves u u D l) (he : Moves u u E r)
    (hl : 0 < l) (hr : 0 < r)
    (ha : Moves u u a 0) (hb : Moves u u b 0)
    (ab : a*b = 1) (ba : b*a = 1)
    (back : Commute (b*(a*(D*E + E*D)*b)ᴴ*a) L) : D*E + E*D = 0 := by
  have h := he.mul hd
  rw [add_comm r l] at h
  exact adjoint_test hard ((hd.mul he).sum h) (by omega) ha hb ab ba back

end ThinCharge.Packet
