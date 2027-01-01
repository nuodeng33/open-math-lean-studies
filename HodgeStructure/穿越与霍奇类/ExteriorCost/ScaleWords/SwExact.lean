import SwAll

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

theorem symmetric [CharZero K] (d : Deck b t L S T) (m : Mirror I J p q S T)
    (w : r ∈ orbit I J) (e : q r = p r) :
    t.comp ((p r).comp b) ∈ L := by
  have z := (returns b t L).smul_mem (2:K)⁻¹ (read_words d m w)
  rw [e,← two_smul K,inv_smul_smul₀ two_ne_zero] at z
  exact z

theorem separate [CharZero K] (d : Deck b t L S T) (m : Mirror I J p q S T)
    (sep : ∀ z, ∃ r ∈ orbit I J, p r = z ∧ q r = 0) (x : Module.End K V) :
    t.comp (x.comp b) ∈ L := by
  obtain ⟨r,g,u,v⟩ := sep x
  have q := read_words d m g
  rw [u,v,add_zero] at q
  exact q

end ScaleWords
