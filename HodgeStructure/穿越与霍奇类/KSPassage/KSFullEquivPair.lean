import KSFullEquivSingle

namespace KSEquiv
open KSTranslate KSLane
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Δ shift)
open KSDeck (V)
variable {M N : Type} [AddCommGroup M] [AddCommGroup N]
    {I J : Type} [AddCommGroup I] [AddCommGroup J]
    (q : Δ →+ I) (r : Δ →+ J) (F : Transport M) (G : Transport N)

theorem start (u : I → J) (h : ∀ a i, u (i+q a)=u i+r a)
    (t : V → I → M →+ N)
    (k : ∀ a z i x, G a z (t z i x) = t (shift a z) (i+q a) (F a z x)) :
    intertwines (direct q F) (direct r G) (fun z => KSLane.start u (t z)) := by
  intro a z x
  have e : (direct r G a z).comp (KSLane.start u (t z)) =
      (KSLane.start u (t (shift a z))).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i v
    rw [AddMonoidHom.comp_apply,startAt,mapIn,k,AddMonoidHom.comp_apply,mapIn,startAt,h]
  exact DFunLike.congr_fun e x

theorem finish (u : I → J) (h : ∀ a i, u (i+q a)=u i+r a)
    (t : V → I → M →+ N)
    (k : ∀ a z i x, G a z (t z i x) = t (shift a z) (i+q a) (F a z x)) :
    intertwines (cartesian r F) (cartesian q G) (fun z => KSLane.endAt u (t z)) := by
  intro a z x
  apply KSTranslate.ext q a
  intro i
  rw [mapOut,endValue,endValue,h,mapOut,k]

theorem matrix (t : V → I → J → M →+ N)
    (k : ∀ a z i j x, G a z (t z i j x) =
      t (shift a z) (i+q a) (j+r a) (F a z x)) :
    intertwines (direct q F) (cartesian r G) (fun z => KSLane.matrix (t z)) := by
  intro a z x
  have e : (cartesian r G a z).comp (KSLane.matrix (t z)) =
      (KSLane.matrix (t (shift a z))).comp (direct q F a z) := by
    apply Finsupp.addHom_ext
    intro i v
    apply KSTranslate.ext r a
    intro j
    rw [AddMonoidHom.comp_apply,mapOut,matrixAt,k,AddMonoidHom.comp_apply,mapIn,matrixAt]
  exact DFunLike.congr_fun e x

end
end KSEquiv