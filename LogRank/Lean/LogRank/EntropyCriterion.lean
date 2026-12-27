module

public import LogRank.EntropyProtocol

/-! The universal analytic target contains no protocols, partitions
or discrete choices of dictionary. The two competing marginals range
over the full probability simplices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

theorem claim_iff_entropy : Claim ↔ EntropyTest := by
  refine ⟨?_,EntropyTest.claim⟩
  intro hc
  obtain ⟨A,t,h⟩ := claim_iff_polyCost.mp hc
  refine ⟨A+2,t,fun X Y _ _ _ _ f b p q hp hq h₁ h₂ _ he hr => ?_⟩
  have ht := hr.protocol hp hq h₁ h₂ he (h _ _ f)
  have hs : 1 ≤ height (bitMatrix f).rank ^ t := one_le_pow₀ (height_pos _)
  rw [Nat.add_mul] at ht
  omega

end LogRank.Signal
