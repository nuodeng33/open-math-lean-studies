import KSFullCoveringTests

namespace KSCovering
open KSSections KSSheaf
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Hom Weight)
open scoped Classical
variable {M N P : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup P] [Module ℂ P]

open KSRegular (Model)
open KSFibre (cannot)
variable {S : Model M} {T : Model N} {V' : Model P}
    {A : Weight M} {B : Weight N} {C : Weight P}
    {D : V → M →+ M} {E : V → N →+ N} {Q : V → P →+ P}
    {F : V → M →+ N} {G : V → N →+ P} {p : V}
    (a : KSSections.Complex S A D) (b : KSSections.Complex T B E)

theorem later (u : KSSections.Map S T A B 1 F)
    (h : ∀ z, KSLane.signed (D z) (E z) (F z))
    (e : cannot A D a V' C Q (fun z => (G z).comp (F z)) (fun i => i+1) p) :
    cannot B E b V' C Q G id p := by
  obtain ⟨i,U,g,w⟩ := e
  refine ⟨i+1,U,g,?_⟩
  intro W y v
  rintro ⟨k,l,t⟩
  apply w W y v
  refine ⟨k.comp (send u W i), -(l.comp (send u W (i+1))),?_⟩
  intro x z
  have q : boundary b W (i+1) (send u W i x) = -send u W (i+1) (boundary a W i x) := by
    have j := DFunLike.congr_fun (KSSections.odd a b u h W i) x
    exact eq_neg_of_add_eq_zero_left j
  have r := t (send u W i x) z
  rw [q,map_neg] at r
  exact r

end
end KSCovering