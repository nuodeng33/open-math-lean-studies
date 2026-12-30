import RoutesTail

namespace Routes

variable {V : Type*} {M : Room V} {j a h e d : ℕ} {x y : Row V}

theorem cop (d : ℕ) : IsCoprime (5:ℤ) (2 + f d) := by
  by_cases t : d = 0
  · subst d; exact ⟨-1,2,by decide⟩
  obtain ⟨z,hz⟩ := f1 (by omega : 1 ≤ d)
  exact ⟨1+2*z,-2,by rw [hz]; ring⟩

theorem lead (a e : ℕ) :
    ∃ z, IsCoprime (5:ℤ) z ∧
      2*f (min e a)+f a*tail a e = f e*z := by
  by_cases v : e ≤ a
  · refine ⟨_,cop (a-e),?_⟩
    simp only [min_eq_left v,tail,ite_eq_left v]
    rw [mul_add,←f_sum,Nat.add_sub_of_le v]
    ring
  · refine ⟨1,isCoprime_one_right,?_⟩
    simp only [min_eq_right (by omega : a ≤ e),tail,ite_eq_right v]
    rw [mul_sub,←f_sum,Nat.add_sub_of_le (by omega : a ≤ e)]
    ring

theorem exact_dvd {c z : ℤ} (h : c ∣ f d) (g : c ∣ f e*z)
    (u : IsCoprime (5:ℤ) z) : c ∣ f e :=
  ((show IsCoprime (f d) z from u.pow_left).of_isCoprime_of_dvd_left h).dvd_of_dvd_mul_right g

end Routes
