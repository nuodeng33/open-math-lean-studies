import OrbitOpenPermit34
import OrbitOpenInverse34

namespace MF25.FullOrbit.Degree34
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false

theorem open_image : (interior (attainable spaceB 2 34)).Nonempty :=
  Recipe.open_of_rank 33 32 34 true permitted rfl (slope X) value_derivative
    integers A B real_entry (fun i j => (finite_entry i j).trans
      (congrFun (congrFun eval_table i) j)) inverse_table

#print axioms open_image
end
end MF25.FullOrbit.Degree34
