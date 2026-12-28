module
public import StructureCompetition.Physical45.FiveTables.CacheL151M2022Done
public import StructureCompetition.Physical45.FiveTables.CacheR151M1085Done
public import StructureCompetition.Physical45.FiveTables.Fast13
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast13
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
theorem exactJ : Jmod 151 2022 1085 = J := by
 ext i j
 rw [←jacobian_entry, lit151_2022_1085_ok]
 unfold lit151_2022_1085
 rw [split_literal]
 unfold J
 congr 1
 apply fromSides_congr
 · intro n hn;apply L151M2022.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
 · intro n hn;apply R151M1085.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast13
