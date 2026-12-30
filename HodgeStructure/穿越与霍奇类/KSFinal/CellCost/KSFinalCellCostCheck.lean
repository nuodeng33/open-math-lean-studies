import KSFinalCcCeiling

-- KSFinalCcCut
#print axioms KSFinal.CellCost.Key
#print axioms KSFinal.CellCost.gate
#print axioms KSFinal.CellCost.delta
#print axioms KSFinal.CellCost.charge
#print axioms KSFinal.CellCost.flux
#print axioms KSFinal.CellCost.read_atom
#print axioms KSFinal.CellCost.opp_cost
#print axioms KSFinal.CellCost.free_charge
#print axioms KSFinal.CellCost.children

-- KSFinalCcFlux
#print axioms KSFinal.CellCost.parent_cost
#print axioms KSFinal.CellCost.gate_flux

-- KSFinalCcPad
#print axioms KSFinal.CellCost.Pad
#print axioms KSFinal.CellCost.Pad.zero_flux
#print axioms KSFinal.CellCost.Pad.scale
#print axioms KSFinal.CellCost.Pad.total
#print axioms KSFinal.CellCost.Compatible
#print axioms KSFinal.CellCost.Compatible.refl
#print axioms KSFinal.CellCost.Compatible.flip
#print axioms KSFinal.CellCost.Compatible.trans
#print axioms KSFinal.CellCost.Compatible.add
#print axioms KSFinal.CellCost.Compatible.pad
#print axioms KSFinal.CellCost.Compatible.same

-- KSFinalCcPacket
#print axioms KSFinal.CellCost.Counts
#print axioms KSFinal.CellCost.output
#print axioms KSFinal.CellCost.output_zero
#print axioms KSFinal.CellCost.output_add
#print axioms KSFinal.CellCost.output_one
#print axioms KSFinal.CellCost.output_flux
#print axioms KSFinal.CellCost.opposite_gates
#print axioms KSFinal.CellCost.output_pad

-- KSFinalCcTrim
#print axioms KSFinal.CellCost.trim
#print axioms KSFinal.CellCost.trim_fixed
#print axioms KSFinal.CellCost.trim_add
#print axioms KSFinal.CellCost.trim_atom
#print axioms KSFinal.CellCost.trim_pad
#print axioms KSFinal.CellCost.trim_gate

-- KSFinalCcPlan
#print axioms KSFinal.CellCost.Plan
#print axioms KSFinal.CellCost.plan_pad
#print axioms KSFinal.CellCost.plan_single
#print axioms KSFinal.CellCost.Plan.add
#print axioms KSFinal.CellCost.Plan.balance
#print axioms KSFinal.CellCost.Plan.cancel
#print axioms KSFinal.CellCost.trim_plan
#print axioms KSFinal.CellCost.plan_of_makes

-- KSFinalCcRun
#print axioms KSFinal.CellCost.Run
#print axioms KSFinal.CellCost.Run.makes
#print axioms KSFinal.CellCost.Run.plan
#print axioms KSFinal.CellCost.Run.scale
#print axioms KSFinal.CellCost.Run.total

-- KSFinalCcRealize
#print axioms KSFinal.CellCost.sum_delta
#print axioms KSFinal.CellCost.run_output
#print axioms KSFinal.CellCost.Pad.run
#print axioms KSFinal.CellCost.Pad.remove
#print axioms KSFinal.CellCost.Plan.run
#print axioms KSFinal.CellCost.run_iff_plan
#print axioms KSFinal.CellCost.live_run

-- KSFinalCcCanonical
#print axioms KSFinal.CellCost.positive
#print axioms KSFinal.CellCost.negative
#print axioms KSFinal.CellCost.Plan.data
#print axioms KSFinal.CellCost.Plan.canonical
#print axioms KSFinal.CellCost.Plan.inflate
#print axioms KSFinal.CellCost.canonical
#print axioms KSFinal.CellCost.all_runs
#print axioms KSFinal.CellCost.exact_runs

-- KSFinalCcProfile
#print axioms KSFinal.CellCost.profile
#print axioms KSFinal.CellCost.profile_sum
#print axioms KSFinal.CellCost.Run.excess
#print axioms KSFinal.CellCost.unsigned
#print axioms KSFinal.CellCost.Run.bound
#print axioms KSFinal.CellCost.Run.tight
#print axioms KSFinal.CellCost.budget

-- KSFinalCcMonotone
#print axioms KSFinal.CellCost.Run.dominates
#print axioms KSFinal.CellCost.optimum
#print axioms KSFinal.CellCost.bill
#print axioms KSFinal.CellCost.bill_mono
#print axioms KSFinal.CellCost.weighted

-- KSFinalCcSlice
#print axioms KSFinal.CellCost.measure
#print axioms KSFinal.CellCost.flux_eq
#print axioms KSFinal.CellCost.measure_atom
#print axioms KSFinal.CellCost.measure_pair
#print axioms KSFinal.CellCost.leaf
#print axioms KSFinal.CellCost.prior
#print axioms KSFinal.CellCost.diff
#print axioms KSFinal.CellCost.prior_empty
#print axioms KSFinal.CellCost.prior_add
#print axioms KSFinal.CellCost.diff_add

-- KSFinalCcStep
#print axioms KSFinal.CellCost.same_layer
#print axioms KSFinal.CellCost.step
#print axioms KSFinal.CellCost.birth
#print axioms KSFinal.CellCost.growth

-- KSFinalCcLayer
#print axioms KSFinal.CellCost.width
#print axioms KSFinal.CellCost.edge
#print axioms KSFinal.CellCost.start
#print axioms KSFinal.CellCost.last_width
#print axioms KSFinal.CellCost.predecessor
#print axioms KSFinal.CellCost.start_eq
#print axioms KSFinal.CellCost.start_nonneg
#print axioms KSFinal.CellCost.start_each
#print axioms KSFinal.CellCost.cost
#print axioms KSFinal.CellCost.due
#print axioms KSFinal.CellCost.reserve
#print axioms KSFinal.CellCost.telescope

-- KSFinalCcBoundary
#print axioms KSFinal.CellCost.edge_add
#print axioms KSFinal.CellCost.due_add
#print axioms KSFinal.CellCost.edge_atom
#print axioms KSFinal.CellCost.due_atom
#print axioms KSFinal.CellCost.due_le

-- KSFinalCcPeak
#print axioms KSFinal.CellCost.storage
#print axioms KSFinal.CellCost.reserve_mono
#print axioms KSFinal.CellCost.peak
#print axioms KSFinal.CellCost.cost_sum
#print axioms KSFinal.CellCost.cost_profile
#print axioms KSFinal.CellCost.cost_nonneg

-- KSFinalCcLeaves
#print axioms KSFinal.CellCost.leaves
#print axioms KSFinal.CellCost.crown
#print axioms KSFinal.CellCost.leaf_live
#print axioms KSFinal.CellCost.crown_live
#print axioms KSFinal.CellCost.crown_size
#print axioms KSFinal.CellCost.leaf_val
#print axioms KSFinal.CellCost.crown_makes

-- KSFinalCcCrown
#print axioms KSFinal.CellCost.leaf_flux
#print axioms KSFinal.CellCost.crown_flux
#print axioms KSFinal.CellCost.crown_profile
#print axioms KSFinal.CellCost.number
#print axioms KSFinal.CellCost.crown_cost
#print axioms KSFinal.CellCost.every_gate

-- KSFinalCcCeiling
#print axioms KSFinal.CellCost.nonzero
#print axioms KSFinal.CellCost.ceiling
#print axioms KSFinal.CellCost.lower_card
#print axioms KSFinal.CellCost.four_bound
