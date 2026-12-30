import KSFullFactorsCombined

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V)
open KSPlane (Δ Lift)
open KSSingle (coords)
open KSShift (one two plain)
open KSAction (compatible slide)
variable {A B : Type} [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]
  (z : V) (b : Bool) (a : Δ)

open KSFrame (atBox atBoth moved onOne onPlain onTwo)

open KSPlane (sector Lift)
open KSShift (columns)
variable [FiniteDimensional ℂ A] [FiniteDimensional ℂ B]
    {U : KSDeck.System A} {W : KSDeck.System B} (T : Lift U) (S : Lift W)
    (m : Γ)

open KSPush (dual convert)

def both (L : Γ → V → Word → Box (A →ₗ[ℂ] B)) :=
  emits b T S L ∧ absorbs b T S L ∧
  emits b (dual S) (dual T) (fun m z => convert (KSTurn.transpose U W) (L m z)) ∧
  absorbs b (dual S) (dual T) (fun m z => convert (KSTurn.transpose U W) (L m z))

theorem segments {L : Γ → V → Word → Box (A →ₗ[ℂ] B)}
    (h : carried b (T.hom S) L) : emits b T S L ∧ absorbs b T S L :=
  ⟨fun z a₀ m => fromOneSlide z b a₀ T S m h,
    fun z a₀ m => intoOneSlide z b a₀ T S m h⟩

theorem paired {F : V → (A →ₗ[ℂ] B)} (x : KSArrow.Realization (U.hom W) b F)
    (L : Γ → V → Word → Box (A →ₗ[ℂ] B))
    (h : ∀ m z, KSPush.carries (T.hom S) m z x.val (L m z)) :
    both b T S L := by
  have a := segments b T S (L:=L) ⟨x.val,h⟩
  refine ⟨a.1,a.2,segments b (dual S) (dual T)
    (L:=fun m z => convert (KSTurn.transpose U W) (L m z)) ?_⟩
  exact ⟨((KSTurn.transpose U W).reverse x).val,
    fun m z => KSPush.reverseMap T S m z (x:=x) (h m z)⟩

end
end KSFactors