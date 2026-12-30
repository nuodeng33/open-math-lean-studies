import KSFullEvaluateProductFirst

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

variable (k : Fin 6) (p : V) (h : base true k p l q ∈ Ω)

theorem overSecond (e : along g a b) (x : level N M Ω) :
    readSecond M' k p b h (transport g f Ω x) =
      KSValuation.act k p f (readSecond M k p a h x) := by
  have c : (readSecond M' k p b h).comp (transport g f Ω) =
      (KSValuation.act k p f).hom.comp (readSecond M k p a h) := by
    apply KSBalanced.unique
    intro z y
    change readSecond M' k p b h (transport g f Ω (word N M z y))=
      KSValuation.act k p f (readSecond M k p a h (word N M z y))
    rw [KSProductOpen.transportWord,wordSecond,wordSecond]
    unfold getSecond
    rw [takeApply,takeApply]
    exact slide _ _ _ _ e _ _
  exact LinearMap.congr_fun c x

theorem emptySecond (x : level N M Ω) :
    readSecond M k p (0 : Test l q N) h x=0 := by
  have c : readSecond M k p (0 : Test l q N) h=0 := by
    apply KSBalanced.unique
    intro z y
    rw [LinearMap.zero_apply]
    change readSecond M k p (0 : Test l q N) h (word N M z y) = 0
    rw [wordSecond]
    exact empty _ _
  rw [c,LinearMap.zero_apply]

theorem bySectionSecond (x : level N M Ω) :
    outputSecond M k p a (KSRawGerm.image (value true k p (frame l q))
      (presheaf N M) h x)=readSecond M k p a h x :=
  KSRawDescend.read (actionsSecond M k p a) h x

theorem naturalSecond (e : along g a b)
    (x : KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M)) :
    outputSecond M' k p b (KSRawGerm.act (value true k p (frame l q))
      (KSProductOpen.arrow g f) x)=KSValuation.act k p f (outputSecond M k p a x) := by
  obtain ⟨U,m,w,rfl⟩ := KSRawGerm.imageRep _ _ x
  rw [KSRawGerm.atGerm]
  erw [bySectionSecond,bySectionSecond]
  exact overSecond f g a b k p m e w

theorem zeroSecond
    (x : KSRawGerm.fibre (value true k p (frame l q)) (presheaf N M)) :
    outputSecond M k p (0 : Test l q N) x=0 := by
  obtain ⟨U,m,w,rfl⟩ := KSRawGerm.imageRep _ _ x
  erw [bySectionSecond]
  exact emptySecond k p m w

end
end KSEvaluateProduct