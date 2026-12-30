import KSFullEvaluateProductSlide

namespace KSEvaluateProduct
open CategoryTheory Opposite KSOctet KSFlex KSContractSlot
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSProjection (frame)
open KSValuation (fibre)
open KSProductOpen (values drop word level)
open KSStem (coefficient)
open KSPin (const evaluate)
variable {k l : Fin 6} {p q : V} {M N : KSSite.Sheaves} {Ω Ψ : Opened}
open KSProductOpen (presheaf transport)
variable {M' N' : KSSite.Sheaves} (f : M ⟶ M') (g : N ⟶ N')
    (a : Test l q N) (b : Test l q N')

variable (k : Fin 6) (p : V) (h : base false k p l q ∈ Ω)

theorem overFirst (e : along g a b) (x : level M N Ω) :
    readFirst M' k p b h (transport f g Ω x) =
      KSValuation.act k p f (readFirst M k p a h x) := by
  have c : (readFirst M' k p b h).comp (transport f g Ω) =
      (KSValuation.act k p f).hom.comp (readFirst M k p a h) := by
    apply KSBalanced.unique
    intro z y
    change readFirst M' k p b h (transport f g Ω (word M N z y))=
      KSValuation.act k p f (readFirst M k p a h (word M N z y))
    rw [KSProductOpen.transportWord,wordFirst,wordFirst]
    unfold getFirst
    rw [takeApply,takeApply]
    exact slide _ _ _ _ e _ _
  exact LinearMap.congr_fun c x

theorem emptyFirst (x : level M N Ω) :
    readFirst M k p (0 : Test l q N) h x=0 := by
  have c : readFirst M k p (0 : Test l q N) h=0 := by
    apply KSBalanced.unique
    intro z y
    rw [LinearMap.zero_apply]
    change readFirst M k p (0 : Test l q N) h (word M N z y) = 0
    rw [wordFirst]
    exact empty _ _
  rw [c,LinearMap.zero_apply]

theorem bySectionFirst (x : level M N Ω) :
    outputFirst M k p a (KSRawGerm.image (value false k p (frame l q))
      (presheaf M N) h x)=readFirst M k p a h x :=
  KSRawDescend.read (actionsFirst M k p a) h x

theorem naturalFirst (e : along g a b)
    (x : KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N)) :
    outputFirst M' k p b (KSRawGerm.act (value false k p (frame l q))
      (KSProductOpen.arrow f g) x)=KSValuation.act k p f (outputFirst M k p a x) := by
  obtain ⟨U,m,w,rfl⟩ := KSRawGerm.imageRep _ _ x
  rw [KSRawGerm.atGerm]
  erw [bySectionFirst,bySectionFirst]
  exact overFirst f g a b k p m e w

theorem zeroFirst
    (x : KSRawGerm.fibre (value false k p (frame l q)) (presheaf M N)) :
    outputFirst M k p (0 : Test l q N) x=0 := by
  obtain ⟨U,m,w,rfl⟩ := KSRawGerm.imageRep _ _ x
  erw [bySectionFirst]
  exact emptyFirst k p m w

end
end KSEvaluateProduct