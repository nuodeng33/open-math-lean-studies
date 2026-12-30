import KSFullDeflateRetains

namespace KSDeflate
open KSRegular KSDown KSTranslate
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V)
open KSPlane (Δ shift)
open KSLevel (Weight)
variable {M N : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup N] [Module ℂ N]
    {S : Model M} {T : Model N} {A : Weight M} {B : Weight N}
    {X : V → M →+ M} {Y : V → N →+ N}

open KSLane (start endAt startAt endValue)
variable {I : Type} [AddCommGroup I] (q : Δ →+ I)
    {F : Transport M} {G : Transport N} {l : M →+ N}
    (e : intertwines F G (fun _ => l))
include e

omit [Module ℂ M] [Module ℂ N] in
theorem summedIntertwines :
    intertwines (direct q F) (direct q G) (fun _ => start id (fun _ : I => l)) := by
  intro a z x
  have w : (direct q G a z).comp (start id (fun _ : I => l)) =
      (start id (fun _ : I => l)).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i y
    simp only [AddMonoidHom.comp_apply,startAt,id_eq,mapIn,e a z]
  exact DFunLike.congr_fun w x

omit [Module ℂ M] [Module ℂ N] in
theorem productIntertwines :
    intertwines (cartesian q F) (cartesian q G) (fun _ => endAt id (fun _ : I => l)) := by
  intro a z x
  apply KSTranslate.ext q a
  intro i
  rw [mapOut,endValue,endValue]
  exact (e a z (x i)).trans (congrArg l (mapOut q F a z i x).symm)

end
end KSDeflate