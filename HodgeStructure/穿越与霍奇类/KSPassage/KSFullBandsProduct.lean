import KSFullBandsEntry

namespace KSBands
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V nice reg)
open KSGerm (goodAt)
variable {M N R : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup R] [Module ℂ R]
    {I J : Type} {p : V}

open KSOperator KSSplice
open KSSingle (coords)
variable (c : ℂ)

theorem sourceScale (u : Both M) (x : Both ℂ) :
    sourceMap (c • u) x = c • sourceMap u x := by
  change (∑ i, ∑ j, x i j • unwhole (c • u) i j) =
    c • (∑ i, ∑ j, x i j • unwhole u i j)
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro j _
  have t : unwhole (c • u) i j=c • unwhole u i j := by
    fin_cases i <;> fin_cases j <;> simp [unwhole,uninner,restore,revertRow,parity]
  rw [t,smul_comm (x i j) c]

theorem targetScale (u : Both (M →ₗ[ℂ] ℂ)) (x : M) :
    targetMap (c • u) x = c • targetMap u x := rfl

theorem middleScale (u : Both (M →ₗ[ℂ] N)) (x : Box M) :
    middleMap (c • u) x = c • middleMap u x := by
  funext i
  change (∑ a, restore (c • u) a i (x a))=c • (∑ a, restore u a i (x a))
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  fin_cases a <;> simp [restore,parityScale]

theorem chooseScale (b : Bool) (u : Both M) :
    choose b (c • u) = c • choose b u := by
  cases b
  · rfl
  exact map_smul (KSOperator.swapped (R:=ℂ)) _ _

end
end KSBands