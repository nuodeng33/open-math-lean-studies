import KSFullSurfaceSplit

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

open KSTranslate (normal normals)
open KSSingle (move transfer)
variable (a : Δ) (z : V) (b : Bool) (l r : Fin 6)

theorem singleShift (j : Period) :
    j+normal b a ∈ labels (shift a z) b ↔ j ∈ labels z b := by
  change KSSingle.coords b (shift a z) = KSDeck.holonomy (j+normal b a) ↔
    KSSingle.coords b z = KSDeck.holonomy j
  calc
    _ ↔ KSBlock.residual (shift a z) b (j+normal b a)=0 := sub_eq_zero.symm
    _ ↔ KSBlock.residual z b j=0 := by rw [KSTranslate.hold]
    _ ↔ _ := sub_eq_zero

theorem pairShift (j : Γ) :
    j+normals a ∈ both (shift a z) ↔ j ∈ both z :=
  and_congr (singleShift a z false j.1) (singleShift a z true j.2)

theorem oneGoes (M : Type) [AddCommGroup M] [Module ℂ M] :
    moves (KSStratum.single KSLocale.fixed b M) (normal b) :=
  fun a z => singleShift a z b

theorem pairGoes : moves (KSStratum.pair KSLocale.fixed) normals :=
  fun a z => pairShift a z

theorem oneReturns (M : Type) [AddCommGroup M] [Module ℂ M] :
    moves (KSStratum.single (across l r) b M) (fun a => normal b (transfer l r a)) := by
  intro a z j
  change j+normal b (transfer l r a) ∈ labels (move l r (shift a z)) b ↔
    j ∈ labels (move l r z) b
  rw [KSSingle.transferAction,singleShift]

theorem pairReturns :
    moves (KSStratum.pair (across l r)) (fun a => normals (transfer l r a)) := by
  intro a z j
  change j+normals (transfer l r a) ∈ both (move l r (shift a z)) ↔ j ∈ both (move l r z)
  rw [KSSingle.transferAction,pairShift]

end
end KSSurface