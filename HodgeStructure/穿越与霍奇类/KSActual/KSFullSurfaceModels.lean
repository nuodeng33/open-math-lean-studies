import KSFullSurfaceSupport

namespace KSSurface
open Filter Topology KSRegular KSPin KSLocale KSStratum KSNative
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSLevel (Weight)
open KSSeed (Period)
open KSKoszul (Box Both)
open KSUniform (labels both)
open scoped Classical
variable {J M W : Type} [AddCommGroup M] [Module ℂ M] [AddCommGroup W] [Module ℂ W]
    {p : V} {i : ℤ} {A : Weight M} {D : V → J → M →+ M}
open KSPlane (Δ shift)
open KSTranslate (Transport)
variable {s : Slice J M W} {F : Transport M} {G : Transport W}

open KSPlane (Lift)
open KSTranslate (fibre box direct cartesian rebase normal normals)
open KSDeflate (flat)
open KSSingle (move transfer)
variable (l r : Fin 6) (b : Bool) {U : KSDeck.System M} (T : Lift U)

theorem origin :
    ModelAt (simple (Γ →₀ Both ℂ)) (KSLevel.total (fun _ => KSSlot.paired ℂ)) 2
      (direct normals flat) (readIn (KSStratum.pair KSLocale.fixed)) (base l) trivial := by
  rw [←firstSupport]
  exact fromIn (bothLocal _) pairGoes (F:=flat) (fun _ _ _ => rfl) (remap normals flat)

theorem terminal :
    ModelAt (each Γ (Both ℂ)) (KSLevel.product (fun _ => KSSlot.paired ℂ)) 2
      (rebase l r (cartesian normals flat))
      (readOut (KSStratum.pair (across l r))) (last l r) trivial := by
  rw [←lastSupport]
  exact fromOut (bothLocal _) (pairReturns l r) (F:=flat) (fun _ _ _ => rfl)
    (fun a z x j => KSTranslate.mapOut normals flat (transfer l r a) (move l r z) j x)

theorem singleLeft :
    ModelAt (simple (Period →₀ Box M)) (KSLevel.total (fun _ => KSSlot.single M)) 1
      (direct (normal b) (box T))
      (readIn (KSStratum.single KSLocale.fixed b M)) (left l b) (fibre T) := by
  rw [←leftSupport l b M]
  exact fromIn (oneLocal _ _ _) (oneGoes b M) (F:=box T)
    (fun _ _ _ => rfl) (remap (normal b) (box T))

theorem singleRight :
    ModelAt (each Period (Box M)) (KSLevel.product (fun _ => KSSlot.single M)) 1
      (rebase l r (cartesian (normal b) (box T))) (readOut (KSStratum.single (across l r) b M))
      (right l r b) (rebase l r (fibre T)) := by
  rw [←rightSupport l r b M]
  exact fromOut (oneLocal _ _ _) (oneReturns b l r M)
    (F:=rebase l r (box T)) (fun _ _ _ => rfl)
    (fun a z x j => KSTranslate.mapOut (normal b) (box T) (transfer l r a) (move l r z) j x)

end
end KSSurface