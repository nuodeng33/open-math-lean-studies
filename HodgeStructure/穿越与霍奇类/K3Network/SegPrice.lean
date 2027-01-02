import SegMain

namespace KSSegre

theorem crossing (m k c : ℕ)
    (H : 4*m ∣ 2*((2*k+2)*m+1)*c) :
    2*m ∣ c := by
  rw [show 4*m=2*(2*m) by omega, Nat.mul_assoc] at H
  have h := Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) H
  rw [show ((2*k+2)*m+1)*c=2*m*((k+1)*c)+c by ring] at h
  exact (Nat.dvd_add_iff_right (Nat.dvd_mul_right _ _)).mpr h

theorem sheet (m k d : ℕ)
    (H : 4*m ∣ 2*((2*k+2)*m+1)*(2*d)) :
    m ∣ d :=
  Nat.dvd_of_mul_dvd_mul_left (by decide : 0 < 2) (crossing m k (2*d) H)

theorem degree (m k d : ℕ) (h : 0 < d) (up : d ≤ m)
    (H : 4*m ∣ 2*((2*k+2)*m+1)*(2*d)) :
    d = m :=
  Nat.le_antisymm up (Nat.le_of_dvd h (sheet m k d H))

theorem price {R K : Type} [CommRing R] [CommRing K]
    (f : R →+* K) (X Y D k l c u i a : R) (m j d : ℕ)
    (hi : i^2 = -1) (hX : X = D+k) (hY : Y = D-k)
    (h₁ : f X=0) (h₂ : f Y=0) (h₃ : f a=0) (hk : f k=0) (hl : f l=0)
    (hr : c*l*cOne X Y k u (m+1) = i*u^(m+1))
    (h : 0 < d) (up : d ≤ m+1)
    (geo : Table f X Y a (1+base X Y D k l c a (m+1)) ((2:R)^m) →
        (4*(m+1) ∣ 2*((2*j+2)*(m+1)+1)*(2*d))) :
    Table f X Y a (1+base X Y D k l c a (m+1)) ((2:R)^m) ∧ d=m+1 := by
  have t := oriented f X Y D k l c u i a m hi hX hY h₁ h₂ h₃ hk hl hr
  exact ⟨t,degree (m+1) j d h up (geo t)⟩

end KSSegre
