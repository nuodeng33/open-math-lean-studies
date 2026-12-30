import KSFullCoefficient
import KSFullNormalChart
import KSFullClosedArrows

namespace KSKoszul
open KSLocal
variable {R M N : Type*} [CommRing R] [AddCommGroup M] [AddCommGroup N]
   [Module R M] [Module R N]

theorem allBoundaries (f g : R × R) (P : M →ₗ[R] N) :
    (∃ B : Box M →ₗ[R] Box N, deriv f g B = top P) ↔ combined f g P := by
  rw [←homResidue]
  constructor
  · rintro ⟨B,h⟩
    have e : assemble (homD f g (view B)) = assemble (slot P) := by
      apply LinearMap.ext
      intro x
      rw [actionsDifferential,assembleView,actionsSlot,h]
    exact ⟨view B,by simpa only [viewAssemble] using congrArg view e⟩
  · rintro ⟨H,h⟩
    refine ⟨assemble H,?_⟩
    funext x
    rw [←actionsDifferential,h,actionsSlot]

theorem allClasses {f g : R × R} (h : Sequence f g (M →ₗ[R] N)) (A : Box M →ₗ[R] Box N)
    (hc : ∀ x, deriv f g A x = 0) :
    ∃ B : Box M →ₗ[R] Box N, ∃ P : M →ₗ[R] N, ∀ x, A x = deriv f g B x + top P x := by
  have h0 : homD f g (view A) = 0 := by
    apply runZero
    intro x
    rw [actionsDifferential,assembleView,hc]
  obtain ⟨H,t,e⟩ := homNormal h _ h0
  refine ⟨assemble H,t,fun x => ?_⟩
  conv_lhs => rw [←assembleView A,e,actionsAdd,actionsSlot,actionsDifferential]

variable {I : Type*} [Fintype I] [DecidableEq I]

theorem middleNonzero {S : Type*} [CommRing S] [Nontrivial S]
    (π : R →+* S) (f g : R × R) (hf : π f.1 = 0 ∧ π f.2 = 0)
    (hg : π g.1 = 0 ∧ π g.2 = 0) (k : I) (p i j : Bool) :
    ¬∃ B : Box (PairBox I R) →ₗ[R] Box (PairBox I R), deriv f g B = top (path p i j) := by
  rw [allBoundaries,←middleQuotient]
  exact localResidue π _ _ hf hg k p i j

noncomputable section
variable (K : Type*) [Field K]

theorem localCrossing (k : I) (i j : Bool) :
    (∀ A : Box (PairBox I (Local K)) →ₗ[Local K] Box (PairBox I (Local K)), (∀ x, deriv (f₀ K) (g₀ K) A x = 0) →
      ∃ B : Box (PairBox I (Local K)) →ₗ[Local K] Box (PairBox I (Local K)), ∃ P : Module.End (Local K) (PairBox I (Local K)),
       ∀ x, A x = deriv (f₀ K) (g₀ K) B x + top P x) ∧
    (∀ p : Bool, ¬∃ B : Box (PairBox I (Local K)) →ₗ[Local K] Box (PairBox I (Local K)), deriv (f₀ K) (g₀ K) B = top (path p i j)) ∧
    (∀ x : Box (PairBox I (Local K)), bottom (absorb j (emit (false ^^ i) (x 0))) -
         bottom (absorb j (emit (true ^^ i) (x 0))) = 0) := by
  refine ⟨fun A h => allClasses (sequenceFree (polynomialSequence K) _) _ h,?_,equalRoutes i j⟩
  intro p
  exact middleNonzero (MvPolynomial.eval (fun _ : Fin 8 => (0:K))) _ _
    (by simp [f₀]) (by simp [g₀]) k p i j

end
end KSKoszul
