module

public import CutRanks.Asymptotic

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule

variable {K X Y : Type} [Field K] [AddCommGroup X] [Module K X] [AddCommGroup Y] [Module K Y]

/-- A rank jump computed entirely in the quotient of a possibly
infinite-dimensional space of directions. -/
theorem jump (S : Submodule K X) (f : X →ₗ[K] Y) (T : Submodule K X)
    (eq : T = S ⊓ f.ker) [FiniteDimensional K (X ⧸ S)] [FiniteDimensional K (S.map f)] :
    FiniteDimensional K (X ⧸ T) ∧
      finrank K (X ⧸ T) = finrank K (X ⧸ S) + finrank K ↥(S.map f) := by
  let L := T.mkQ.domRestrict S
  let R := f.domRestrict S
  have ker : R.ker = L.ker := by
    rw [LinearMap.ker_domRestrict,LinearMap.ker_domRestrict,ker_mkQ,eq]
    ext x
    simp
  have e : (S.map f) ≃ₗ[K] S.map T.mkQ :=
    (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict S f).symm).trans
      (R.quotKerEquivRange.symm.trans ((quotEquivOfEq _ _ ker).trans
      (L.quotKerEquivRange.trans (LinearEquiv.ofEq _ _ (LinearMap.range_domRestrict S T.mkQ)))))
  have lift := quotientQuotientEquivQuotient T S (eq.le.trans inf_le_left)
  have := e.finiteDimensional
  have := lift.symm.finiteDimensional
  have finite := Module.Finite.of_submodule_quotient (S.map T.mkQ)
  have rank := finrank_quotient_add_finrank (S.map T.mkQ)
  rw [lift.finrank_eq,←e.finrank_eq] at rank
  exact ⟨finite,rank.symm⟩

lemma finite_kernel (f : X →ₗ[K] Y) [FiniteDimensional K Y] :
    FiniteDimensional K (X ⧸ f.ker) ∧ finrank K (X ⧸ f.ker) ≤ finrank K Y :=
  ⟨f.quotKerEquivRange.symm.finiteDimensional,
    f.quotKerEquivRange.finrank_eq.trans_le (Submodule.finrank_le _)⟩

lemma subkernel (S : Submodule K X) (f : X →ₗ[K] Y)
    [FiniteDimensional K (X ⧸ S)] [FiniteDimensional K Y] :
    FiniteDimensional K (X ⧸ (S ⊓ f.ker)) ∧
    finrank K (X ⧸ (S ⊓ f.ker)) ≤ finrank K (X ⧸ S)+finrank K Y := by
  obtain ⟨finite,rank⟩ := jump S f _ rfl
  exact ⟨finite,rank.trans_le (Nat.add_le_add_left (Submodule.finrank_le _) _)⟩

lemma codim_mono {S T : Submodule K X} (le : S ≤ T) [FiniteDimensional K (X ⧸ S)] :
    finrank K (X ⧸ T) ≤ finrank K (X ⧸ S) := by
  have e := quotientQuotientEquivQuotient S T le
  have eq := finrank_quotient_add_finrank (T.map S.mkQ)
  rw [e.finrank_eq] at eq
  omega

end
end MultiplicationBudget.Variations
