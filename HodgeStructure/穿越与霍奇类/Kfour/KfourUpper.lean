import KfourUntwist

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]
variable {M : Model K R} {S : Stock M} {b f c u : R} {Q : ℤ}

theorem make (H : Fabric S b f c u Q) {a m k s t j : ℤ}
    (hk : a*(1-m) = 2*k) (he : a*Q+30*s+100*t = m*j) :
    target M b c u m (a*m^2) := by
  obtain ⟨x,hr,h₁,h₂,h₃⟩ := build H a m k s t j hk
  refine ⟨x,s,t,hr,?_,?_,?_⟩
  · rw [h₁]
    push_cast
    ring
  · rw [h₁,h₂]
    push_cast
    ring
  · rw [h₁,h₂,h₃]
    exact top_eq H he

theorem uniform (H : Fabric S b f c u Q) (m : ℕ) :
    target M b c u m (price m*(m:ℤ)^2) := by
  obtain ⟨s,t,j,k,e,h⟩ := price_suffices m Q
  exact make H h e

theorem attainable (H : Fabric S b f c u Q) {a m : ℤ}
    (hk : 2 ∣ a*(1-m)) (he : (Int.gcd m 10:ℤ) ∣ a*Q) :
    target M b c u m (a*m^2) := by
  obtain ⟨k,h⟩ := hk
  obtain ⟨s,t,j,e⟩ := residue he
  exact make H h e

end Kfour
