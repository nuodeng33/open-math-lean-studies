import OrbitMiddlePermit32
import OrbitMiddleInverse32

namespace MF25.FullOrbit.Degree32
open Polynomial StructureCompetition.PrefixFamilies StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 12000
set_option linter.style.longLine false


theorem exact_middle : domain 32 ⊆ attainable spaceS 1 32 :=
  Recipe.single_power inputs boundS rfl 31 false power (slope X) power_derivative
    integers A B real_entry (fun i j => (finite_entry i j).trans
      (congrFun (congrFun eval_table i) j)) inverse_table

#print axioms exact_middle
end
end MF25.FullOrbit.Degree32
