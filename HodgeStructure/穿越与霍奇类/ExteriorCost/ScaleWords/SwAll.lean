import SwParity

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

theorem double_read [CharZero K] (d : Deck b t L S T) (m : Mirror I J p q S T)
    (u : r ∈ I) (v : s ∈ J) (i j : ℕ) :
    p (r^i*s^j) + q (r^i*s^j) ∈ returns b t L := by
  obtain ⟨e,_⟩ := m.l _ u
  obtain ⟨f,_⟩ := m.r _ v
  rw [reflected m u v (d.c _ e _ f),signs,m.mul,straight m,straight m]
  by_cases z : (i+j)%2=0
  · rw [ite_eq_left z,one_mul]
    have w : p r ^ i * p s ^ j ∈ returns b t L := all_even d e f i j z
    exact (returns b t L).add_mem w w
  · rw [ite_eq_right z,neg_mul,one_mul,add_neg_cancel]
    exact (returns b t L).zero_mem

theorem read_words [CharZero K] (d : Deck b t L S T) (m : Mirror I J p q S T)
    (w : r ∈ orbit I J) : p r + q r ∈ returns b t L := by
  change r ∈ (returns b t L).comap (p+q)
  exact pairs m.lie_l m.lie_r (fun _ u _ v i j => double_read d m u v i j) w

end ScaleWords
