import CaFunctional

namespace CanonicalRows

variable {ι V A K : Type} [DecidableEq ι] [Ring A] [Field K] [Algebra K A]
variable (D : Data ι V A K)

theorem read_slots (s : Finset ι) (L : A →ₗ[K] K) (h : Reads D s L)
    (n t : ℕ) (l : List V) (m : l.length = 2*n) :
    L (points D s ^ t * letters D s l) =
        pf D.pair n l * ((-1 : K)^n * L (points D s ^ (t+n))) := by
  induction n generalizing t l with
  | zero =>
    have hz : l = [] := List.eq_nil_of_length_eq_zero (by simpa using m)
    rw [hz,letters_nil,mul_one,pf,pow_zero,one_mul,one_mul,add_zero]
  | succ n ih =>
    obtain _|⟨w,l⟩ := l
    · simp at m
    let c := (-1 : K)^n * L (points D s ^ (t+1+n))
    have y : ∀ z : List V, z.length + 1 = ([] : List V).length + l.length →
        L (points D s ^ (t+1) * letters D s z) = pf D.pair n z * c := by
      intro z hz
      apply ih
      simp only [List.length_cons,List.length_nil] at m hz
      omega
    rw [measure_step D s w t L h, minor_apply D s w (t+1) L [] l _ y,
        scalar_minor,pf, pow_succ]
    unfold c
    rw [show t+1+n=t+(n+1) by omega]
    ring

end CanonicalRows
