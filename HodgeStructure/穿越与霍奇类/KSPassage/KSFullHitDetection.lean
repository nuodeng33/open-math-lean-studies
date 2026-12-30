import KSFullFlowSpecific

namespace KSHit
open KSKoszul KSSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSLevel (Weight Hom)
variable {M N P Q : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N]
  [AddCommGroup P] [AddCommGroup Q] {I J : Type}
variable {A : Weight M} {D : M →+ M} {E : N →+ N} {F : M →+ N}

/-- An actual homogeneous cycle with image outside the full boundary
group. This detects the map on cohomology of an integer degree. -/
def sees (A : Weight M) (D : M →+ M) (E : N →+ N) (F : M →+ N) :=
  ∃ i, ∃ x ∈ A i, D x=0 ∧ ¬∃ y, E y=F x

def spans (A : Weight M) :=
  ∀ {R : Type} [AddCommGroup R] (u : M →+ R), (∀ i x, x ∈ A i → u x=0) → ∀ x, u x=0

theorem whole (M : Type) [AddCommGroup M] [Module ℂ M] : spans (base M) :=
  fun _ a x => a 0 x (fun h => (h rfl).elim)

def axis (a : Fin 4) (x : M) : Box M := fun i => if a=i then x else 0

theorem axisIn (a : Fin 4) (x : M) : axis a x ∈ single M (position a) := by
  intro i h
  exact ite_eq_right (show a≠i from fun g => h (congrArg position g.symm))

theorem spanOne (M : Type) [AddCommGroup M] [Module ℂ M] : spans (single M) := by
  intro R _ u h x
  have e : ∑ i, axis i (x i) = x := by
    funext j
    simp [axis,Finset.sum_apply]
  rw [←e,map_sum]
  exact Finset.sum_eq_zero (fun i _ => h _ _ (axisIn i _))

theorem spanTwo : spans (paired ℂ) := by
  intro R _ u h x
  rw [←KSKoszul.deltaExpansion x,map_sum]
  apply Finset.sum_eq_zero
  intro i _
  rw [map_sum]
  apply Finset.sum_eq_zero
  intro j _
  apply h (position i + position j)
  apply Submodule.smul_mem
  apply access.mpr
  intro a b v
  exact ite_eq_right (show ¬(i=a ∧ j=b) from fun t => v (by rw [t.1,t.2]))

end
end KSHit