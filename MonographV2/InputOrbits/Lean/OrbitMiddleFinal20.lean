import OrbitMiddlePermit20
import OrbitMiddleInverse20

namespace MF25.FullOrbit.Degree20
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false


theorem exact_middle : domain 20 ⊆ attainable spaceA 1 20 :=
  Recipe.single_power inputs boundA rfl 19 true power (slope X) power_derivative
    integers A B real_entry (fun i j => (finite_entry i j).trans
      (congrFun (congrFun eval_table i) j)) inverse_table

#print axioms exact_middle
end
end MF25.FullOrbit.Degree20
