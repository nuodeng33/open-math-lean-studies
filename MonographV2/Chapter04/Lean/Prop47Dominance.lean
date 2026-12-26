import Prop47DiskCoverage
import Prop47OriginalFramedCoverage
namespace MultiplicationBudget.DropUnion
open Set Topology CategoryTheory AlgebraicTopology
noncomputable section

/-- Proposition 4.7, original framed version with actual limiting spaces
and the full closed dominant output, not merely its degree-32 stratum. -/
theorem prop47_original_framed_closed_dominant
    (x:prop47HMod24.obj (TopCat.of DropSphere24)) (hx:x≠0)
    (hfill:(prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=0):
    closure (prop47Output (ActualSpacesA ∪ ActualSpacesB ∪ ActualSpacesC))=univ:=
  prop47_all_target_closed_output (prop47_original_framed_coverage x hx hfill)

/-- Literal output-coefficient form of Proposition 4.7, retaining the
original three six-product wires and all eight free output weights. -/
theorem prop47_original_framed_closed_wire_dominant
    (x:prop47HMod24.obj (TopCat.of DropSphere24)) (hx:x≠0)
    (hfill:(prop47HMod24.map (TopCat.ofHom prop47SphereOmegaHat)).hom x=0):
    closure (prop47WireOutput .square16 ∪ prop47WireOutput .product20 ∪
      prop47WireOutput .product24)=univ:=by
  rw [←prop47_actual_dominant_wire_outputs]
  exact prop47_original_framed_closed_dominant x hx hfill

#print axioms prop47_original_framed_closed_dominant
#print axioms prop47_original_framed_closed_wire_dominant
end
end MultiplicationBudget.DropUnion
