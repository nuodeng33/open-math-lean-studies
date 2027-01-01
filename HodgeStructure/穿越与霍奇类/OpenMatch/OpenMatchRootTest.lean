import OpenMatchLeave

namespace OpenMatch

open Finset

variable {ι : Type*} [DecidableEq ι]
variable {s : Finset ι} {p q : ι → ι} {x y : ι}

variable {M : Type*} [AddCommGroup M] [Module ℚ M]

variable {z : ι} {U : Submodule ℚ M}

theorem anchored_test (D : System ι M) (hd : Keeps D z U) (h : D.pair ∉ U)
    (hq : Pairs s q) (hz : z ∈ s) (k : ℕ) (hs : s.card = 2*k+2) :
    ∃ f : (M ⧸ U) →ₗ[ℚ] ℚ, ∀ p, Pairs s p →
      f (U.mkQ (D.value s p)) = bit s p q := by
  obtain ⟨L,hL,hL'⟩ := anchored D hd hq hz k hs
  have hn : U.mkQ D.pair ≠ 0 := by
    rw [Submodule.mkQ_apply,Ne,Submodule.Quotient.mk_eq_zero]
    exact h
  obtain ⟨b,hb⟩ := Module.Projective.exists_dual_eq_one ℚ hn
  have hmap : U ≤ U.comap L := fun v hv => hL' v hv
  refine ⟨b.comp (U.mapQ U L hmap),?_⟩
  intro p hp
  change b (U.mkQ (L (D.value s p))) = _
  rw [hL p hp,map_smul,map_smul,hb,smul_eq_mul,mul_one]

end OpenMatch
