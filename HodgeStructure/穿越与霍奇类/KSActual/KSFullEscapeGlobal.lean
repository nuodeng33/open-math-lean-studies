import KSFullEscapeConservative

namespace KSEscape
open CategoryTheory CategoryTheory.Limits KSSite KSValuation KSConductor KSDeflate KSDown
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSRegular (Model)
open KSTranslate (Transport intertwines)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

variable (k : Fin 6) {F : Transport M} {G : Transport N}
    (a : Stage S A X F) (b : Stage T B Y G)
    (r : Retract S A X T B Y) (e : intertwines F G (fun _ => r.π))

theorem zeroAt (i : ℤ) (O : KSProjection.Domain) (x : KSDown.fixed k O a i)
    (y : KSProjection.above k O) :
    (((graded k a b r.forward e (add_zero i)).val.app (Opposite.op O)) x).val.val y =
      r.π (x.val.val y) := by
  have q (j : ℤ) (s : i+0=j) :
      (((graded k a b r.forward e s).val.app (Opposite.op O)) x).val.val y =
        r.π (x.val.val y) := by subst j;rfl
  exact q i (add_zero i)

def globalMap : object k a ⟶ object k b where
  f i := graded k a b r.forward e (add_zero i)
  comm' := by
    intro i j w
    change i+1=j at w
    subst j
    rw [diffOf k a rfl,diffOf k b rfl]
    apply mapOf k a b
    intro O
    apply LinearMap.ext
    intro x
    apply KSDown.ext b
    intro y
    change Y y.val ((((graded k a b r.forward e (add_zero i)).val.app (Opposite.op O)) x).val.val y) =
      (((graded k a b r.forward e (add_zero (i+1))).val.app (Opposite.op O))
        (KSDown.differential a k O i x)).val.val y
    erw [zeroAt k a b r e i O x y,zeroAt k a b r e (i+1) O _ y]
    exact (r.pro y.val (x.val.val y)).symm

theorem across (p : V) :
    (identify k p a).hom ≫ (mapped k p).map (globalMap k a b r e) =
      collapse a.space b.space p r ≫ (identify k p b).hom := by
  apply HomologicalComplex.Hom.ext
  funext i
  exact KSConductor.naturality k p a b r.forward e (add_zero i)

theorem globalQuasi : QuasiIso (globalMap k a b r e) := by
  apply quasiTest k
  intro p
  let := quasi a.space b.space p r
  rw [←quasiIso_iff_comp_left (identify k p a).hom,across]
  infer_instance

def iso :
    DerivedCategory.Q.obj (object k a) ≅ DerivedCategory.Q.obj (object k b) :=
  letI := globalQuasi k a b r e
  asIso (DerivedCategory.Q.map (globalMap k a b r e))

end
end KSEscape