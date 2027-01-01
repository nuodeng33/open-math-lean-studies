import JetSquareIdeal

namespace JetSquare

variable {R : Type*} [CommRing R]

theorem power_remainder {a b g t : R} (m i : ℕ) (h : g^i ∣ a - t*b) :
    ∃ x y : R, a^m = b*x + g^(i*m)*y := by
  obtain ⟨u,hu⟩ := h
  have hs : a - g^i*u = t*b := by rw [← hu,sub_sub_cancel]
  obtain ⟨c,hc⟩ := sub_dvd_pow_sub_pow a (g^i*u) m
  rw [hs,mul_pow] at hc
  refine ⟨t*c,u^m,?_⟩
  rw [← pow_mul] at hc
  rw [sub_eq_iff_eq_add.mp hc]
  ring

end JetSquare
