import JetSquareBound

namespace JetSquare

open Polynomial

theorem approximate (l : ℕ) : ∃ p, Root l p := by
  induction l with
  | zero => exact ⟨1,seed⟩
  | succ n ih =>
    obtain ⟨p,hp⟩ := ih
    exact extend hp

variable {R : Type*} [CommRing R] [Algebra ℚ R]

theorem plug {l : ℕ} {p : ℚ[X]} (hp : Root l p) (z : R) :
    ∃ w : R, 1+z-(aeval z p)^2=z^(l+1)*w := by
  obtain ⟨u,hu⟩ := hp.2.2
  refine ⟨aeval z u,?_⟩
  have eq := congrArg (aeval z) hu
  simpa only [map_add,map_sub,map_mul,map_pow,map_one,aeval_X] using eq

end JetSquare
