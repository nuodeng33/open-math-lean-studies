import Prop47Dominance
import Prop47OriginalUnframedCoverage
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section

/-- Theorem 4.8 also covers an actual framed mod-two homological filling,
because the even-B retraction fixes every actual degree-drop frame. -/
theorem prop47_original_framed_filling_odd_B
    (x:prop47HMod24.obj (TopCat.of DropSphere24)) (hx:x≠0)
    (hfill:(prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=0):
    Odd OrderedB.N:=by
  rw [←Nat.not_even_iff_odd]
  intro hEven
  obtain ⟨_,_,⟨Φ,hΦ,hpi,hfix⟩⟩:=actual_grassmann_stiefel_retractions_if_B_even hEven
  let Ψ:OmegaHatUnion→Prop47FramePi31:=fun F=>⟨Φ F.val,hpi F.val F.property⟩
  have hΨ:Continuous Ψ:=(continuousOn_iff_continuous_domRestrict.mp hΦ).subtype_mk _
  have hInj:=prop47_original_framed_no_fill_of_retraction
    (fun P hP=>sphereFrame_mem_OmegaHatUnion hP) Ψ hΨ
    (fun P=>hfix _ (sphereFrame_mem_OmegaHatUnion P.property)
      (sphereFrame_isFrame8Pi31 P.property).2)
  apply hx
  apply hInj
  change (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=
    (prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom 0
  rw [hfill,map_zero]

#print axioms prop47_original_framed_filling_odd_B
#print axioms prop47_original_filling_odd_B
end
end MultiplicationBudget.DropUnion
