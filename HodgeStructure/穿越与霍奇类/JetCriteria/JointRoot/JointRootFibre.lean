import JointRootQuartic

namespace JointRoot

variable {R S : Type*} [CommRing R] [CommRing S]

theorem specialise {a b h P : R} {J : Ideal R}
    (hc : Quartic a b - P*h^2 ∈ J)
    (φ : R →+* S) (hφ : ∀ z ∈ J, φ z = 0) {W : S} (hw : W^2 = φ P) :
    (W*φ h)^2 = Quartic (φ a) (φ b) := by
  have he := hφ _ hc
  unfold Quartic at *
  rw [map_sub, map_add, map_mul, map_pow, map_pow, map_pow, sub_eq_zero] at he
  rw [mul_pow, hw, he]

theorem splitQuartic (a b : S) {k : S} (hk : k^4 = -1) :
    2 * Quartic a b =
      ((a-k*b)^2 + (a+k*b)^2) * (a-k*b) * (a+k*b) := by
  unfold Quartic
  calc
    _ = 2*a^4 - 2*k^4*b^4 := by rw [hk]; ring
    _ = _ := by ring

theorem land {x y h u : S} (he : 2*h^2 = (x^2+y^2)*x*y)
    {t : S} (ht : t^2 = 2) (hu : y*u = 1) :
    (t*h*u^2)^2 = (x*u)^3 + x*u := by
  calc
    _ = t^2*h^2*u^4 := by ring
    _ = (x^2+y^2)*x*y*u^4 := by rw [ht, he]
    _ = (x*u)^3*(y*u) + (x*u)*(y*u)^3 := by ring
    _ = _ := by rw [hu, one_pow, mul_one, mul_one]

theorem affine {a b h : S} (hc : h^2 = Quartic a b)
    {k t u : S} (hk : k^4 = -1) (ht : t^2 = 2) (hu : (a+k*b)*u = 1) :
    (t*h*u^2)^2 = ((a-k*b)*u)^3 + (a-k*b)*u := by
  exact land (by rw [hc, splitQuartic a b hk]) ht hu

end JointRoot
