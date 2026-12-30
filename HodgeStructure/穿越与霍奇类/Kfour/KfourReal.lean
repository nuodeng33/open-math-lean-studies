import KfourProfile

namespace Kfour
variable {K R : Type*} [AddCommGroup K] [CommRing R]
variable {M : Model K R} {S : Stock M} {b f c u : R}

theorem complete_lift (H : Fabric S b f c u 1) {m r : ℤ} (h : allowed m r) :
    target M b c u m r := by
  obtain ⟨a,ha,hp,hd⟩ := recover h
  rw [ha]
  apply attainable H hp
  rwa [mul_one]

theorem rank_list (H : Fabric S b f c u 1) (m : ℕ) (r : ℤ) :
    (allowed m r ∧ target M b c u m r) ↔ price m*(m:ℤ)^2 ∣ r := by
  rw [←exact_profile]
  exact ⟨fun h => h.1,fun h => ⟨h,complete_lift H h⟩⟩

theorem common (H : Fabric S b f c u 1) (m : ℕ) :
    (∀ r, allowed m r → price m*(m:ℤ)^2 ∣ r) ∧
      target M b c u m (price m*(m:ℤ)^2) :=
  ⟨fun r => (exact_profile m r).mp,uniform H m⟩

theorem square_ten (H : Fabric S b f c u 1) :
    (∀ r, allowed 10 r → 1000 ∣ r) ∧ target M b c u 10 1000 :=
  common H 10

end Kfour
