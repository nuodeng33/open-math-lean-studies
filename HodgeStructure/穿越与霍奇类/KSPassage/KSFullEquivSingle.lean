import KSFullTranslateCompose

namespace KSEquiv
open KSTranslate KSLane
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ shift)
open KSDeck (V)
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {I J : Type} [AddCommGroup I] [AddCommGroup J]
    (q : Δ →+ I) (r : Δ →+ J) (F : Transport M) (G : Transport N)

theorem out (t : V → I → M →+ N)
    (h : ∀ a z i x, G a z (t z i x) = t (shift a z) (i+q a) (F a z x)) :
    intertwines (direct q F) G (fun z => KSLane.out (t z)) := by
  intro a z x
  have e : (G a z).comp (KSLane.out (t z)) =
      (KSLane.out (t (shift a z))).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i v
    rw [AddMonoidHom.comp_apply,outAt,h,AddMonoidHom.comp_apply,mapIn,outAt]
  exact DFunLike.congr_fun e x

theorem into (t : V → I → M →+ N)
    (h : ∀ a z i x, G a z (t z i x) = t (shift a z) (i+q a) (F a z x)) :
    intertwines F (cartesian q G) (fun z => KSLane.into (t z)) := by
  intro a z x
  apply KSTranslate.ext q a
  intro i
  rw [mapOut,intoAt,intoAt,h]

end
end KSEquiv