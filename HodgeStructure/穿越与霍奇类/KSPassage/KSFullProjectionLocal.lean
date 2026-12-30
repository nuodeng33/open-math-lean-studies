import KSFullNetworkBoth

namespace KSProjection
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V planeMap)
open KSPlane (Δ shift)
open KSPatch (D W)
open KSOuter
open KSSections (Open)
variable {k s t : Fin 6}

/-- The actual linear coordinate change used in the period map. -/
def frame (k : Fin 6) : V ≃ₜ W where
  toFun z := KSPatch.glue k (KSPatch.arrange z)
  invFun w := KSPatch.unpack (KSPatch.split k w)
  left_inv z := by dsimp only; rw [KSPatch.splitGlue,KSPatch.unpackPackage]
  right_inv w := by dsimp only; rw [KSPatch.packageUnpack,KSPatch.glueSplit]
  continuous_toFun := (KSPatch.complexGlue k).continuous.comp KSPatch.complexArrange.continuous
  continuous_invFun := KSPatch.complexUnpack.continuous.comp (KSPatch.complexSplit k).continuous

theorem hol (k : Fin 6) : ContDiff ℂ ω (frame k) :=
  (KSPatch.complexGlue k).comp KSPatch.complexArrange

theorem inverseHol (k : Fin 6) : ContDiff ℂ ω (frame k).symm :=
  KSPatch.complexUnpack.comp (KSPatch.complexSplit k)

theorem localQuotient : IsLocalHomeomorph KSSeed.quotient :=
  KSTorus.localProj.comp
    (KSSeed.P.home.symm.isLocalHomeomorph.comp KSSeed.cover.symm.toHomeomorph.isLocalHomeomorph)

theorem localProject : IsLocalHomeomorph (Atlas.project (B:=KSSeed.Four)) := by
  intro x
  choose p h e using fun i => localQuotient (x i)
  refine ⟨OpenPartialHomeomorph.pi p,?_,?_⟩
  · exact fun i _ => h i
  funext y i
  exact congrFun (e i) (y i)

theorem localPlane (k : Fin 6) : IsLocalHomeomorph (planeMap k) :=
  localProject.comp (frame k).isLocalHomeomorph

theorem onto (k : Fin 6) : Function.Surjective (planeMap k) := by
  intro x
  refine ⟨(frame k).symm (Atlas.chart x x),?_⟩
  change Atlas.project (frame k _) = _
  rw [Homeomorph.apply_symm_apply]
  exact Atlas.returns (Atlas.central x)

theorem move (s t : Fin 6) (z : V) : planeMap t (KSSingle.move s t z) = planeMap s z := by
  rw [planeMap,planeMap,KSSingle.move,KSPatch.packageUnpack,KSSingle.unpacked]

end
end KSProjection