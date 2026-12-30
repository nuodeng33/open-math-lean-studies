import KSFullTranslateNodes

namespace KSTranslate
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSPlane (Δ shift)
open KSLevel (Weight Hom)
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]
    {I : Type} [AddCommGroup I]

open KSSingle (move transfer mark coords)
open KSSeed (Period)
open KSPlane (Lift sector reset)
open KSBlock (stage singleBar label doubleD oneD defaultD)
open KSKoszul (Box Both)
open KSFrame (atBox)
open KSAction (slide)
variable (a : Δ) (z : V) (b : Bool)

variable (s t : Fin 6)

def rebase (F : Transport M) : Transport M :=
  fun a z => F (transfer s t a) (move s t z)

def respects (S : Model M) :=
  ∀ (s t : Fin 6) (z : V) (u : V → M), S.ok (move s t z) u → S.ok z (u ∘ move s t)

theorem finite (M : Type) [AddCommGroup M] [Module ℂ M] : respects (simple M) :=
  fun s t _ _ h => FiniteAt.pre (KSSingle.moveRegular s t) h

theorem several (I M : Type) [AddCommGroup M] [Module ℂ M] : respects (each I M) :=
  fun s t _ _ h i => FiniteAt.pre (KSSingle.moveRegular s t) (h i)

theorem round : move t s (move s t z) = z := by rw [KSRecode.atlas,KSSingle.self]

omit [Module ℂ M] in
theorem baseAction {F : Transport M} (h : Action F) : Action (rebase s t F) := by
  constructor
  · intro y x
    rw [rebase,map_zero,h.start]
  intro u v y x
  rw [rebase,rebase,rebase,map_add,h.comp,KSSingle.transferAction]

theorem baseRegular {F : Transport M} {S : Model M}
    (f : ∀ a, Morph S S (F a)) (u : respects S) : Morph S S (rebase s t F a) := by
  refine ⟨fun y => (f _).scales (move s t y),?_⟩
  intro y x h
  have g : S.ok (move t s (move s t y)) x := by rw [round]; exact h
  have c := (f (transfer s t a)).sends (u t s (move s t y) x g)
  have d := u s t y _ c
  apply S.equal d
  exact Filter.Eventually.of_forall fun l => by
    simp only [Function.comp_apply,rebase,round]

theorem baseValid {F : Transport M} {S : Model M} {A : Weight M} {D : V → M →+ M}
    (h : Valid S A D F) (r : respects S) :
    Valid S A (D ∘ move s t) (rebase s t F) := by
  refine ⟨baseAction s t h.data,fun a => baseRegular a s t h.hol r,
    fun a z => h.grade (transfer s t a) (move s t z),?_⟩
  intro a z x
  simp only [rebase,Function.comp_apply,KSSingle.transferAction,h.chain _ _ _]

end
end KSTranslate