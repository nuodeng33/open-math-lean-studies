import RoutesRows
import Mathlib.RingTheory.Coprime.Lemmas

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem five : Prime (5:ℤ) := by norm_num

theorem f_ne (i : ℕ) : f i ≠ 0 := pow_ne_zero _ (by decide : (5:ℤ) ≠ 0)

theorem f_le (u : d ≤ e) : f d ∣ f e := pow_dvd_pow _ u

theorem f_sum (d e : ℕ) : f (d+e) = f d * f e := pow_add _ _ _

theorem f_small (h : f d ∣ f e) : d ≤ e := by
  exact (pow_le_pow_iff_right₀ (by decide : (1:ℤ) < 5)).mp
    (Int.le_of_dvd (by unfold f; positivity : 0 < f e) h)

theorem f1 (b : 1 ≤ d) : (5:ℤ) ∣ f d := by
  simpa [f] using f_le b

theorem skip_two {z : ℤ} (h : f d ∣ 2*z) : f d ∣ z := by
  have r : IsCoprime (5:ℤ) 2 := ⟨1,-2,by decide⟩
  exact (show IsCoprime (f d) 2 from r.pow_left).dvd_of_dvd_mul_left h

theorem bump {z : ℤ} (h : f (d+1) ∣ f d * z) : 5 ∣ z := by
  rw [f_sum, show f 1 = 5 by decide] at h
  exact (mul_dvd_mul_iff_left (f_ne d)).mp h

theorem nonunit {z : ℤ} (h : ¬ (5:ℤ) ∣ z) (g : f d ∣ f e * z) :
    d ≤ e := by
  by_contra! t
  exact h (bump (dvd_trans (f_le t) g))

end Routes
