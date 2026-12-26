import Prop47OriginalFramedNoFill
import Ch4.LiteralSphere
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section

/-- If the actual canonical sphere's nonzero mod-two homology class vanishes
in the actual compactified frame bundle, every degree-32 target is covered.
This uses exact missing-target projection and Gram--Schmidt, not abstract
retraction or Euler bridge assumptions. -/
theorem prop47_original_framed_coverage
    (x:prop47HMod24.obj (TopCat.of DropSphere24)) (hx:x≠0)
    (hfill:(prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=0):
    ∀ p:E32,p (Fin.last 32)≠0→
      ∃ F∈OmegaHatUnion,p∈Submodule.span ℝ (Set.range F) := by
  apply all_degree32_covered_of_no_sphere_retraction (Ω_hat := OmegaHatUnion) (fun _ hF => hF.1)
  rintro ⟨Ψ,hc,hpi,hfix⟩
  let Ψsub:OmegaHatUnion→Prop47FramePi31:=fun F=>⟨Ψ F.val,hpi F.val F.property⟩
  have hΨ:Continuous Ψsub:= (continuousOn_iff_continuous_domRestrict.mp hc).subtype_mk _
  have hInj:=prop47_original_framed_no_fill_of_retraction (Ωhat := OmegaHatUnion)
    (fun P hP=>sphereFrame_mem_OmegaHatUnion hP) Ψsub hΨ
    (fun P=>hfix P.val P.property)
  apply hx
  apply hInj
  change (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=
    (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom 0
  rw [hfill,map_zero]

#print axioms prop47_original_framed_coverage
end
end MultiplicationBudget.DropUnion
