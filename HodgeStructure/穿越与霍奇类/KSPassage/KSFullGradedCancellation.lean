import KSFullGradedBetween

namespace KSGraded
open KSChannel KSClasses
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRidge (Diagram r left right last here)
open KSPorts (onSupport)
open KSDeck (V)
open KSBlock (defaultD)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z] {s t : Fin 6} {L : Diagram X Y Z}

variable (h : Proper s t L)

theorem valid (p : KSFlow.coherent s t L) : relation h := by
  obtain ⟨_,u,v,w⟩ := p
  refine ⟨?_,?_,?_⟩
  · intro p z l
    obtain ⟨F,f⟩ := u p
    exact KSClasses.cancels (source z) (enters false z) center (enters true z)
      (a h false z) (b h p false z) (a h true z) (b h p true z)
      l (f z).1 (f z).2
  · intro i j z l
    obtain ⟨F,f⟩ := v i j
    exact KSClasses.cancels (enters i z) center (leaves s t j z) center
      (b h false i z) (c h false j z) (b h true i z) (c h true j z)
      l (f z).1 (f z).2
  intro p z l
  obtain ⟨F,f⟩ := w p
  exact KSClasses.cancels center (leaves s t false z) (target s t z) (leaves s t true z)
    (c h p false z) (d h false z) (c h p true z) (d h true z)
    l (f z).1 (f z).2

end
end KSGraded