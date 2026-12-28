module
public import StructureCompetition.Physical45.FiveTables.CacheL151M2399Done
public import StructureCompetition.Physical45.FiveTables.CacheR151M1008Done
public import StructureCompetition.Physical45.FiveTables.Fast16
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast16
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
theorem exactJ : Jmod 151 2399 1008 = J := by
 ext i j
 rw [←jacobian_entry, lit151_2399_1008_ok]
 unfold lit151_2399_1008
 rw [split_literal]
 unfold J
 congr 1
 apply fromSides_congr
 · intro n hn;apply L151M2399.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
 · intro n hn;apply R151M1008.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast16
