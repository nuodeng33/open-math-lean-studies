import KSFullMaterialRight

namespace KSResidue
open CategoryTheory KSPin KSJet
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSLevel (Weight)
open KSRegular (simple)
variable {M : Type} [AddCommGroup M] [Module ℂ M] {A : Weight M}
    {X : V → M →+ M} {p : V} {i : ℤ} {L : Object p}

variable (u : KSSections.Complex (simple M) A X) (h : ∀ x, X p x=0)
    {f g : stalk u p ⟶ stalk u p}

/- All homotopies of this model become literal equalities after evaluation. -/
include h in
theorem equal (t : Homotopy f g) (i : ℤ) (x : piece p (simple M) A i) :
    value ((f.f i).hom x : piece p (simple M) A i) =
      value ((g.f i).hom x : piece p (simple M) A i) := by
  have d : i-1+1=i := by omega
  rw [t.comm i,dNext_eq _ (show (ComplexShape.up ℤ).Rel i (i+1) from rfl),
    prevD_eq _ (show (ComplexShape.up ℤ).Rel (i-1) i from d),
    derivative u p rfl,derivative u p d]
  let H : piece p (simple M) A (i+1) →ₗ[R p] piece p (simple M) A i :=
    (t.hom (i+1) i).hom
  let U : piece p (simple M) A i →ₗ[R p] piece p (simple M) A (i-1) := (t.hom i (i-1)).hom
  let G : piece p (simple M) A i →ₗ[R p] piece p (simple M) A i := (g.f i).hom
  change value (H (send (KSSections.moves u) rfl p x) +
    send (KSSections.moves u) d p (U x) + G x) = value (G x)
  have e : value (send (KSSections.moves u) (show i+1=i+1 from rfl) p x)=0 := by
    rw [valSend,h]
  rw [valAdd,valAdd,KSBlade.erases H _ e,valSend,h,zero_add,zero_add]

include h in
theorem surviving (a : stalk u p ⟶ L) (b : L ⟶ stalk u p)
    (t : Homotopy (a ≫ b) (𝟙 _)) (i : ℤ) :
    Function.Surjective ((atPoint p (simple M) A i).comp (b.f i).hom) := by
  intro y
  refine ⟨(a.f i).hom (constant p (simple M) y),?_⟩
  apply Subtype.ext
  exact (equal u h t i (constant p (simple M) y)).trans (valConst y)

end
end KSResidue