import KSFullLawsTarget

namespace KSLaws
open KSRegular
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period)
open KSBlock (stage singleBar)
open KSSingle (move)
open KSPlane (Lift grid reset)
open KSRecode (summed expanded)
open KSRidge (B P C)
variable {X Y Z : Type} [AddCommGroup X] [Module ℂ X] [AddCommGroup Y] [Module ℂ Y]
  [AddCommGroup Z] [Module ℂ Z]
variable (s t k : Fin 6) (b : Bool)

variable [FiniteDimensional ℂ X] [FiniteDimensional ℂ Z]
  {U : KSDeck.System (X →ₗ[ℂ] Z)} (T : Lift U)
  {H : (grid (X →ₗ[ℂ] Z)).Total}

theorem entry (m : Γ) (e : (grid (X →ₗ[ℂ] Z)).hom 3 H) :
    localMap (fun z =>
      (KSSplice.cross (X:=X) (Y:=Z) (reset m z) b).realizes 4 (KSBlock.data z T H m)) :=
  KSBands.equivalent (KSBands.through b (reset m)) (KSBands.shifted T H m) 4
    (fun z => (KSRadial.homotopy (reset m z) T m (KSSlot.simple _)
      (KSRadial.crossing _ b) e).scales)

theorem cross (e : (grid (X →ₗ[ℂ] Z)).hom 3 H) :
    Morph (simple (B X)) (each Period (singleBar Z))
      (fun z => KSRidge.pairHom b T (move s k z) H) :=
  matrix (T:=fun i j z =>
    let m := KSBlock.joint b i j
    (KSSplice.cross (X:=X) (Y:=Z) (reset m (move s k z)) b).realizes 4
      (KSBlock.data (move s k z) T H m))
    (fun i j => KSRegular.pre (entry b T (KSBlock.joint b i j) e) (KSSingle.moveRegular s k))

theorem between (e : (grid (X →ₗ[ℂ] Z)).hom 3 H) :
    Morph (simple (B X)) (each Period (singleBar Z))
      (fun z => KSRidge.betweenCharts s t k (KSRidge.pairHom b T (move s k z) H)) := by
  have a : localMap (fun _ => summed (M:=KSKoszul.Box X) s k Period) :=
    fixed _ (KSChannel.summed (X:=X) s k).scales
  have d : Morph (each Period (singleBar Z)) (each Period (singleBar Z))
      (fun _ => expanded k t Period) :=
    KSRegular.finish id (F:=fun _ _ => KSRecode.switch k t)
      (fun _ => fixed _ (KSWeighted.recodes k t (KSSlot.single Z)).scales)
  exact d.comp ((cross s k b T e).comp a)

end
end KSLaws