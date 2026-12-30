import KSFullFactorsTogether

namespace KSFactors
open KSUnary KSKoszul KSOperator
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (admissible incoming outgoing ambient)
open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSPaths (opening closing)
open KSPush (a b c d dual convert)
variable {L : KSSeed.LatticeMap} (X : KSSingle.Twelve L)

def endpoints :=
  (∀ i, removes (!i) (incoming L (admissible 4) i) (fun m z => a X m z i)) ∧
  (∀ i, inserts i (dual (incoming L (admissible 4) i))
    (fun m z => convert (KSTurn.evaluation (KSDeck.incoming L (slots 4) i)) (a X m z i))) ∧
  (∀ i, inserts i (outgoing L (admissible 5) i) (fun m z => d X m z i)) ∧
  (∀ i, removes (!i) (dual (outgoing L (admissible 5) i)) (fun m z => d X m z i))

section
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : KSPlane.Lift U) (i : Bool)

theorem incomingEnd {F : Γ → V → Word → Box (A →ₗ[ℂ] ℂ)}
    (h : carried (!i) (dual T) F) : inserts i T F :=
  fun z a m => adding z i a T m h

theorem outgoingEnd {F : Γ → V → Word → Box A}
    (h : carried (!i) T F) : removes (!i) T F :=
  fun z a m => removing z (!i) a T m h

theorem initialArrows {f : V → A} (x : KSArrow.Realization U (!i) f)
    (F : Γ → V → Word → Box A)
    (h : ∀ m z, KSPush.carries T m z x.val (F m z)) :
    removes (!i) T F ∧ inserts i (dual T) (fun m z => convert (KSTurn.evaluation U) (F m z)) := by
  have u : carried (!i) T F := ⟨x.val,h⟩
  have v : carried (!i) (dual (dual T)) (fun m z => convert (KSTurn.evaluation U) (F m z)) :=
    ⟨((KSTurn.evaluation U).reverse x).val,fun m z => KSPush.reverseVector T m z (x:=x) (h m z)⟩
  exact ⟨outgoingEnd T i u,incomingEnd (dual T) i v⟩

theorem finalArrows {f : V → (A →ₗ[ℂ] ℂ)} (x : KSArrow.Realization (KSTurn.dual U) (!i) f)
    (F : Γ → V → Word → Box (A →ₗ[ℂ] ℂ))
    (h : ∀ m z, KSPush.carries (dual T) m z x.val (F m z)) :
    inserts i T F ∧ removes (!i) (dual T) F := by
  have u : carried (!i) (dual T) F := ⟨x.val,h⟩
  exact ⟨incomingEnd T i u,outgoingEnd (dual T) i u⟩

end

theorem ends : endpoints X := by
  have u (i : Bool) :=
    initialArrows (incoming L (admissible 4) i) i (opening X false i).1
      (fun m z => a X m z i) (fun m z => KSPush.openingA X m z false i)
  have v (i : Bool) :=
    finalArrows (outgoing L (admissible 5) i) i (closing X false i).2
      (fun m z => d X m z i) (fun m z => KSPush.closingD X m z false i)
  exact ⟨fun i => (u i).1,fun i => (u i).2,fun i => (v i).1,fun i => (v i).2⟩

end
end KSFactors