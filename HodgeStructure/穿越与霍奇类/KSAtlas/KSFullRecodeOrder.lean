import KSFullRecodeChart

namespace KSRecode
open KSUnary KSBar Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul (Box)
open KSShift (source columns)
open KSBlock (label index residual)
open KSDeck (V Γ)
open KSSeed (Period)
open KSSingle (transfer move mark)
open KSPlane (reset Lift)
variable {M N A B : Type} [AddCommGroup M] [AddCommGroup N]
  [AddCommGroup A] [Module ℂ A] [AddCommGroup B] [Module ℂ B]

def focused (x : Word → Box A) := ∀ i, order (horizontal i) (fun w => x w i)

omit [Module ℂ A] [Module ℂ B] [AddCommGroup A] [AddCommGroup B] in
theorem post (x : Word → Box A) (f : A → B) (h : focused x) :
    focused (fun s i => f (x s i)) :=
  fun i s t e => congrArg f (h i s t e)

omit [Module ℂ A] in
theorem complete (x : Word → Box A) (h : focused x) :
    ∀ p, order p (columns x p) := by
  intro p s t e
  funext i
  by_cases m : p=horizontal i
  · subst p
    simp only [columns,KSOperator.sheet,ite_true,h i s t e]
  simp [columns,KSOperator.sheet,m]

variable {S : KSBar.Complex M} {T : KSBar.Complex N}
    {r : ℂ × ℂ} (L : KSModel.Tensor S T (KSShift.one A r))

theorem pulled (s t : Fin 6) (x : Word → Box A) (h : focused x) :
    (switch s t).comp (KSSplice.leg L (fun w => x (transfer s t ∘ w))) =
      (KSSplice.leg L x).comp (switch s t) :=
  realizes (transfer s t) S L (columns x) (complete x h) 3

end
end KSRecode