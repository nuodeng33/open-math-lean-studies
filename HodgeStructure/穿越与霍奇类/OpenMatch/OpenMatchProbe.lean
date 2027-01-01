import OpenMatchInduct

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

theorem scalar_test (D : System ι M) (h : D.pair ≠ 0) (hq : Pairs s q)
    (k : ℕ) (hs : s.card = 2*k+2) :
    ∃ R : M →ₗ[ℚ] ℚ, ∀ p, Pairs s p → R (D.value s p) = bit s p q := by
  obtain ⟨L,hL⟩ := open_test D hq k hs
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one ℚ h
  refine ⟨b.comp L, ?_⟩
  intro p hp
  rw [LinearMap.comp_apply,hL p hp,map_smul,hb,smul_eq_mul,mul_one]

end OpenMatch
