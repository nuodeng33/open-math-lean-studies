import KSFullConveyInitial

namespace KSConvey
open CategoryTheory KSSite KSDetection
open scoped Matrix Manifold ContDiff
noncomputable section

open KSRegular (Model)
open KSTranslate (Transport)
open KSDeck (V)
open KSLevel (Weight)
open KSBundle (Bundle)
open KSDown (Stage)
open KSRealize (native represents)
open DerivedCategory (Q)
variable {M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {S : Model M} {A : Weight M} {X : V → M →+ M} {F : Transport M}
    {G : Transport W} {H : Set V} {k : Fin 6} {u : Stage S A X F} {b : Bundle G} {i : ℤ}

def vertex (k : Fin 6) (H : Set V) (b : Bundle G) (i : ℤ) : Ambient :=
  Q.obj (native k H b i)

def scale (a : represents k u H b i) :
    Q.obj (object k u) ≅ vertex k H b i :=
  let f := Classical.choose a
  @asIso _ _ _ _ (Q.map f) (Classical.choose_spec a).2

end
end KSConvey