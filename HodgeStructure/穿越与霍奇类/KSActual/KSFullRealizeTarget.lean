import KSFullBundleComparison

namespace KSRealize
open CategoryTheory HomologicalComplex KSSite KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRegular (Model)
open KSTranslate (Transport intertwines)
open KSDeflate (Retract)
open KSDeck (V)
open KSLevel (Weight)
open KSBundle (Bundle geometric)
open KSNative (ModelAt)
open KSResolve (ExactRead)
variable {M N W : Type} [AddCommGroup M] [Module ℂ M]
    [AddCommGroup N] [Module ℂ N] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}
    {F : Transport M} {G : Transport N} {H : Set V} {R : Transport W}
    {q : V → N →ₗ[ℂ] W} {i : ℤ}

/-- Geometric endpoint. The coefficient datum consists only of the lift of a support,
a finite multiplier and its cohomological degree. -/
def native (k : Fin 6) (H : Set V) (b : Bundle R) (i : ℤ) : CochainComplex Sheaves ℤ :=
  (HomologicalComplex.single Sheaves (ComplexShape.up ℤ) i).obj (geometric k H b)

variable (k : Fin 6) (u : Stage S A X F) (v : Stage T B Y G)
    (b : Bundle R) (h : ModelAt T B i G q H R) (c : ExactRead T B Y q i)

include h in
def compare :
    KSResolve.target k v q i ≅ native k H b i :=
  (HomologicalComplex.single Sheaves (ComplexShape.up ℤ) i).mapIso
    (KSBundle.comparison k v b h)

include h c in
def toNative : object k v ⟶ native k H b i :=
  KSResolve.augment k v c ≫ (compare k v b h).hom

theorem toNativeQuasi : QuasiIso (toNative k v b h c) := by
  rw [toNative,quasiIso_iff_comp_right]
  exact KSResolve.supported k v c

end
end KSRealize