import KSFullBandsTensor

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

theorem fromScale (u : Box (M →ₗ[ℂ] N)) (x : Box M) :
    fromOne (c • u) x = c • fromOne u x := by
  change (∑ a, revertRow (c • u) a (x a)) = c • (∑ a, revertRow u a (x a))
  rw [Finset.smul_sum]
  apply Finset.sum_congr rfl
  intro a _
  fin_cases a <;> simp [revertRow]

theorem intoScale (u : Box (M →ₗ[ℂ] N)) (x : M) :
    intoOne (c • u) x = c • intoOne u x := rfl

theorem removeScale (u : Box M) (x : Both ℂ) :
    remove (c • u) x = c • remove u x := by
  funext i
  change (∑ b, x b i • revertRow (parity (c • u)) b)=
    c • (∑ b, x b i • revertRow (parity u) b)
  rw [Finset.smul_sum,parityScale]
  apply Finset.sum_congr rfl
  intro b _
  have t : revertRow (c • parity u) b=c • revertRow (parity u) b := by
    fin_cases b <;> simp [revertRow]
  rw [t,smul_comm (x b i) c]

theorem adjoinScale (u : Box (M →ₗ[ℂ] ℂ)) (x : Box M) :
    adjoin (c • u) x = c • adjoin u x := by
  funext i j
  change parity (c • u) i (x j) = c • parity u i (x j)
  rw [parityScale]
  rfl

theorem dropScale (b : Bool) (u : Box M) (x : Both ℂ) :
    KSDg.first b (c • u) x = c • KSDg.first b u x := by
  cases b
  · exact removeScale c u x
  exact removeScale c u (KSOperator.swapped x)

theorem joinScale (b : Bool) (u : Box (M →ₗ[ℂ] ℂ)) (x : Box M) :
    KSDg.last b (c • u) x = c • KSDg.last b u x := by
  cases b
  · change KSOperator.swapped (R:=ℂ) (adjoin (c • u) x) = c • KSOperator.swapped (R:=ℂ) (adjoin u x)
    rw [adjoinScale,map_smul]
  exact adjoinScale c u x

end
end KSBands