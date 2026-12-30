import KSFullPushOperators

namespace KSPush
open KSUnary KSOperator KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (grid Lift Cell sector)
open KSDeck (V Γ)
open KSDg (stream)
variable {A B C : Type}
    [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
    [AddCommGroup B] [Module ℂ B] [FiniteDimensional ℂ B]
    [AddCommGroup C] [Module ℂ C] [FiniteDimensional ℂ C]
    {U : KSDeck.System A} {W : KSDeck.System B} {Z : KSDeck.System C}

variable (T : Lift U) (S : Lift W) (m : Γ) (z : V) {b : Bool}

def convert (M : KSTurn.Map U W) (F : Word → Box A) (s : Word) (i : Fin 4) :=
  M.lin (F s i)

theorem reverse {f : V → A} {x : KSArrow.Realization U b f}
    {F : Word → Box A} (M : KSTurn.Map U W)
    (u : ∀ a, M.lin (T.U (m,0) z a) = S.U (m,0) z (M.lin a))
    (h : carries T m z x.val F) :
    carries S m z (M.reverse x).val (convert M F) := by
  intro s i
  rw [convert,h,u]
  change S.U _ _ (M.lin _) = S.U _ _
    ((((M.pulls b).apply x.val).letter i s m).val z)
  rw [KSSheet.pulling]
  rfl

def dual : Lift (KSTurn.dual U) := T.hom Lift.constant

theorem reverseVector {f : V → A} {x : KSArrow.Realization U b f}
    {F : Word → Box A} (h : carries T m z x.val F) :
    carries (dual (dual T)) m z ((KSTurn.evaluation U).reverse x).val
      (convert (KSTurn.evaluation U) F) := by
  refine reverse T (dual (dual T)) m z (x:=x) (KSTurn.evaluation U) ?_ h
  intro a
  apply LinearMap.ext
  intro φ
  rfl

theorem reverseMap {f : V → (A →ₗ[ℂ] B)} {x : KSArrow.Realization (U.hom W) b f}
    {F : Word → Box (A →ₗ[ℂ] B)} (h : carries (T.hom S) m z x.val F) :
    carries ((dual S).hom (dual T)) m z ((KSTurn.transpose U W).reverse x).val
      (convert (KSTurn.transpose U W) F) := by
  refine reverse (T.hom S) ((dual S).hom (dual T)) m z (x:=x) (KSTurn.transpose U W) ?_ h
  intro a
  apply LinearMap.ext
  intro φ
  apply LinearMap.ext
  intro t
  rfl

theorem reverseScalar {f : V → (A →ₗ[ℂ] ℂ)}
    {x : KSArrow.Realization (KSTurn.dual U) b f}
    {F : Word → Box (A →ₗ[ℂ] ℂ)} (h : carries (dual T) m z x.val F) :
    carries (dual T) m z ((KSTurn.identity (KSTurn.dual U)).reverse x).val F :=
  reverse (dual T) (dual T) m z (x:=x) (KSTurn.identity _) (fun _ => rfl) h

end
end KSPush