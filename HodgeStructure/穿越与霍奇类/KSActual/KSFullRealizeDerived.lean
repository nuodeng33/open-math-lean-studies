import KSFullRealizeTarget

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

variable (k : Fin 6) (u : Stage S A X F) (v : Stage T B Y G)
    (b : Bundle R) (r : Retract S A X T B Y) (e : intertwines F G (fun _ => r.π))
    (h : ModelAt T B i G q H R) (c : ExactRead T B Y q i)

def represents (k : Fin 6) (u : Stage S A X F) (H : Set V) (b : Bundle R) (i : ℤ) :=
  ∃ f : object k u ⟶ native k H b i, QuasiIso f ∧
    (IsIso (DerivedCategory.Q.map f))

include v r e h c in
theorem realize : represents k u H b i := by
  let f := KSEscape.globalMap k u v r e
  let g := toNative k v b h c
  have a : QuasiIso f := KSEscape.globalQuasi k u v r e
  have d : QuasiIso g := toNativeQuasi k v b h c
  have y : QuasiIso (f ≫ g) := inferInstance
  exact ⟨f ≫ g,y,inferInstance⟩

include r h c in
theorem via (s : KSReduced.realized k u r G) : represents k u H b i := by
  obtain ⟨t,_⟩ := s
  exact realize k u (r.stage t u) b r t h c

end
end KSRealize