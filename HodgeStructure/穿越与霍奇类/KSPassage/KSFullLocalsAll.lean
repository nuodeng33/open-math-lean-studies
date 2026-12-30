import KSFullLocalsDifferentials

namespace KSLocals
open KSRegular KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ nice)
open KSSeed (Period)
open KSPlane (reset)
open KSSingle (move coords)
open KSBlock (residual oneD doubleD defaultD)
variable {M : Type} [AddCommGroup M] [Module ℂ M]
    {p : V} {f g : V → ℂ × ℂ}

open KSRidge (r left last right)
open KSBlock (stage singleBar)

theorem whole (M : Type) [AddCommGroup M] [Module ℂ M] :
    localMap (fun _ => defaultD M) :=
  fixed _ (KSChannel.center (X:=M)).moves.scales

theorem head : localMap r :=
  KSRegular.start id (F:=fun m z => doubleD z m) two

theorem terminal (s t : Fin 6) :
    Morph (each Γ stage) (each Γ stage) (last s t) :=
  KSRegular.finish id (F:=fun m z => doubleD (move s t z) m)
    (fun m => KSRegular.pre (two m) (KSSingle.moveRegular s t))

theorem before (b : Bool) : localMap (left M b) :=
  KSRegular.start id (F:=fun i z => oneD z b M i) (one b)

theorem after (s t : Fin 6) (b : Bool) :
    Morph (each Period (singleBar M)) (each Period (singleBar M)) (right s t M b) :=
  KSRegular.finish id (F:=fun i z => oneD (move s t z) b M i)
    (fun i => KSRegular.pre (one b i) (KSSingle.moveRegular s t))

end
end KSLocals