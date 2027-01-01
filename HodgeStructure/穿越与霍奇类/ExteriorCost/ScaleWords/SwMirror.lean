import SwBilinear

namespace ScaleWords

variable {K V H : Type} [Field K] [AddCommGroup V] [Module K V]
variable [AddCommGroup H] [Module K H]
variable {b : H →ₗ[K] V} {t : V →ₗ[K] H}
variable {a x y u v : Module.End K V}
variable {A M N : Module.End K H}
variable {L : Submodule K (Module.End K H)}
variable {S T : Set (Module.End K V)}
variable {R : Type} [Ring R] [Algebra K R]
variable {p q : R →ₗ[K] Module.End K V}
variable {I J : Submodule K R} {r s : R}

structure Mirror (I J : Submodule K R) (p q : R →ₗ[K] Module.End K V)
    (S T : Set (Module.End K V)) : Prop where
  mul : ∀ r s, p (r*s) = p r * p s
  rev : ∀ r s, q (r*s) = q s * q r
  unit : q 1 = 1
  l : ∀ r ∈ I, p r ∈ S ∧ q r = -p r
  r : ∀ r ∈ J, p r ∈ T ∧ q r = -p r
  unit_p : p 1 = 1
  lie_l : Lie I
  lie_r : Lie J

theorem pal (d : Mirror I J p q S T) (w : q r = -p r) (n : ℕ) :
    q (r^n) = (-1:Module.End K V)^n * (p r)^n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,pow_zero,one_mul,d.unit]
  | succ n ih =>
    rw [pow_succ',d.rev,w,ih,pow_succ,pow_succ]
    noncomm_ring

theorem straight (d : Mirror I J p q S T) (r : R) (n : ℕ) :
    p (r^n) = p r ^ n := by
  induction n with
  | zero => rw [pow_zero,pow_zero,d.unit_p]
  | succ n ih => rw [pow_succ,d.mul,ih,pow_succ]

end ScaleWords
