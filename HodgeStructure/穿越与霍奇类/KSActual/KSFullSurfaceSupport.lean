import KSFullSurfaceLabels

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

open KSDeck (planeMap surface)
open KSPlane (Lift)
open KSTranslate (fibre box direct cartesian rebase normal normals)
open KSDeflate (flat)
open KSSingle (move transfer)
variable (l r : Fin 6) (b : Bool) {U : KSDeck.System M} (T : Lift U)

def base (k : Fin 6) := (planeMap k) ⁻¹' surface k
def left (k : Fin 6) (b : Bool) := {z | KSReframe.simple k b (planeMap k z)}
def right (l r : Fin 6) (b : Bool) := {z | KSReframe.simple r b (planeMap l z)}
def last (l r : Fin 6) := (planeMap l) ⁻¹' surface r
def trivial : Transport ℂ := fun _ _ => AddMonoidHom.id _

theorem firstSupport : actual (KSStratum.pair KSLocale.fixed)=base l := by
  ext z
  exact KSUniform.joint z l

theorem leftSupport (M : Type) [AddCommGroup M] [Module ℂ M] :
    actual (KSStratum.single KSLocale.fixed b M)=left l b := by
  ext z
  exact KSUniform.onto z b l

theorem rightSupport (M : Type) [AddCommGroup M] [Module ℂ M] :
    actual (KSStratum.single (across l r) b M)=right l r b := by
  ext z
  change (labels (move l r z) b).Nonempty ↔ KSReframe.simple r b (planeMap l z)
  rw [KSUniform.onto (move l r z) b r,KSProjection.move]

theorem lastSupport : actual (KSStratum.pair (across l r))=last l r := by
  ext z
  change (both (move l r z)).Nonempty ↔ planeMap l z ∈ surface r
  rw [KSUniform.joint (move l r z) r,KSProjection.move]

end
end KSSurface