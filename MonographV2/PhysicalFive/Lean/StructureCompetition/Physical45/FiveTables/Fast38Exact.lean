module
public import StructureCompetition.Physical45.FiveTables.CacheL473M2399Done
public import StructureCompetition.Physical45.FiveTables.CacheR473M1549Done
public import StructureCompetition.Physical45.FiveTables.Fast38
@[expose] public section
namespace StructureCompetition.Physical45.Radial.FiveReduction.Fast38
open Marks45 Transition45 RawPolynomial
noncomputable section
set_option maxRecDepth 16000
set_option maxHeartbeats 30000000
theorem exactJ : Jmod 473 2399 1549 = J := by
 ext i j
 rw [←jacobian_entry, lit473_2399_1549_ok]
 unfold lit473_2399_1549
 rw [split_literal]
 unfold J
 congr 1
 apply fromSides_congr
 · intro n hn;apply L473M2399.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
 · intro n hn;apply R473M1549.exact_table
   have bound : ∀ i : Fin 39, address (slot i)<48 := by decide +kernel
   exact lt_of_le_of_lt hn (bound i)
end
end StructureCompetition.Physical45.Radial.FiveReduction.Fast38
