import JetSquarePlug

namespace JetSquare

open Polynomial

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem undo (l : ℕ) (p : ℚ[X]) (b t g v : R) (hu : b*t=1) :
    form b g v - t^(4*l)*changed l p b t g v =
      (b*g)^2 * (1 + g^2*t^2 - (aeval (g^2*t^2) p)^2) := by
  rw [normalize,← mul_assoc (t^(4*l)),← mul_pow,mul_comm t b,hu,one_pow,one_mul]
  unfold form
  have e : b^2*t^2=1 := by rw [← mul_pow,hu,one_pow]
  calc
    _ = (b*g)^2 + g^4 - (b*g)^2 * (aeval (g^2*t^2) p)^2 := by ring
    _ = (b*g)^2 + g^4*(b^2*t^2) - (b*g)^2 * (aeval (g^2*t^2) p)^2 := by rw [e,mul_one]
    _ = _ := by ring

theorem high {l : ℕ} {p : ℚ[X]} (hp : Root l p) (b t g v : R) (hu : b*t=1) :
    g^(2*l+4) ∣ form b g v - t^(4*l)*changed l p b t g v := by
  obtain ⟨w,hw⟩ := plug hp (g^2*t^2)
  rw [undo l p b t g v hu,hw]
  refine ⟨b^2 * t^(2*(l+1))*w,?_⟩
  ring

end JetSquare
