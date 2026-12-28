module
public import StructureCompetition.Physical45.FiveTables.CacheL2293M1008Done
public import StructureCompetition.Physical45.FiveTables.CacheR2293M2399Done
public import StructureCompetition.Physical45.FiveTables.Fast43
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast43
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
theorem exactJ : Jmod 2293 1008 2399 = J := by
 ext i j
 rw [←jacobian_entry, lit2293_1008_2399_ok]
 unfold lit2293_1008_2399
 rw [split_literal]
 unfold J
 congr 1
 apply fromSides_congr
 · intro n hn;apply L2293M1008.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
 · intro n hn;apply R2293M2399.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast43
