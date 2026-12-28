module
public import StructureCompetition.Physical45.FiveTables.CacheL151M1085Done
public import StructureCompetition.Physical45.FiveTables.CacheR151M2022Done
public import StructureCompetition.Physical45.FiveTables.Fast6
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast6
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
theorem exactJ : Jmod 151 1085 2022 = J := by
 ext i j
 rw [←jacobian_entry, lit151_1085_2022_ok]
 unfold lit151_1085_2022
 rw [split_literal]
 unfold J
 congr 1
 apply fromSides_congr
 · intro n hn;apply L151M1085.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
 · intro n hn;apply R151M2022.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast6
