import KSFinalSnOrbit

-- KSFinalSnTrace
#print axioms KSFinal.SpinNorm.V
#print axioms KSFinal.SpinNorm.F
#print axioms KSFinal.SpinNorm.mulF
#print axioms KSFinal.SpinNorm.lam
#print axioms KSFinal.SpinNorm.rad
#print axioms KSFinal.SpinNorm.traceForm
#print axioms KSFinal.SpinNorm.diagForm
#print axioms KSFinal.SpinNorm.left
#print axioms KSFinal.SpinNorm.leftInv
#print axioms KSFinal.SpinNorm.left_right
#print axioms KSFinal.SpinNorm.left_left
#print axioms KSFinal.SpinNorm.trace_diagonal

-- KSFinalSnCarrier
#print axioms KSFinal.SpinNorm.target
#print axioms KSFinal.SpinNorm.right
#print axioms KSFinal.SpinNorm.rightInv
#print axioms KSFinal.SpinNorm.right_right
#print axioms KSFinal.SpinNorm.right_left
#print axioms KSFinal.SpinNorm.target_diagonal
#print axioms KSFinal.SpinNorm.carrier
#print axioms KSFinal.SpinNorm.carrier_iso

-- KSFinalSnWords
#print axioms KSFinal.SpinNorm.Slot
#print axioms KSFinal.SpinNorm.Bag
#print axioms KSFinal.SpinNorm.Mask
#print axioms KSFinal.SpinNorm.total
#print axioms KSFinal.SpinNorm.mass
#print axioms KSFinal.SpinNorm.width
#print axioms KSFinal.SpinNorm.Supported
#print axioms KSFinal.SpinNorm.Rich
#print axioms KSFinal.SpinNorm.Tied
#print axioms KSFinal.SpinNorm.Tile
#print axioms KSFinal.SpinNorm.Fits
#print axioms KSFinal.SpinNorm.total_of_tied
#print axioms KSFinal.SpinNorm.total_neg
#print axioms KSFinal.SpinNorm.total_sub
#print axioms KSFinal.SpinNorm.Tied.neg
#print axioms KSFinal.SpinNorm.Tied.dual
#print axioms KSFinal.SpinNorm.Tied.sub
#print axioms KSFinal.SpinNorm.mass_neg
#print axioms KSFinal.SpinNorm.mass_zero
#print axioms KSFinal.SpinNorm.mass_nn
#print axioms KSFinal.SpinNorm.mass_add_le
#print axioms KSFinal.SpinNorm.Fits.mass_eq
#print axioms KSFinal.SpinNorm.Fits.support
#print axioms KSFinal.SpinNorm.supported_neg

-- KSFinalSnRecipes
#print axioms KSFinal.SpinNorm.Paid
#print axioms KSFinal.SpinNorm.Cup
#print axioms KSFinal.SpinNorm.Paid.lower
#print axioms KSFinal.SpinNorm.Tight
#print axioms KSFinal.SpinNorm.Tight.neg
#print axioms KSFinal.SpinNorm.Tight.dual
#print axioms KSFinal.SpinNorm.Tight.extend

-- KSFinalSnPieces
#print axioms KSFinal.SpinNorm.unitAt
#print axioms KSFinal.SpinNorm.diff
#print axioms KSFinal.SpinNorm.duo
#print axioms KSFinal.SpinNorm.comp
#print axioms KSFinal.SpinNorm.unit_total
#print axioms KSFinal.SpinNorm.duo_total
#print axioms KSFinal.SpinNorm.diff_total
#print axioms KSFinal.SpinNorm.duo_mass
#print axioms KSFinal.SpinNorm.diff_mass
#print axioms KSFinal.SpinNorm.comp_tied
#print axioms KSFinal.SpinNorm.comp_mass
#print axioms KSFinal.SpinNorm.comp_self
#print axioms KSFinal.SpinNorm.tile_diff
#print axioms KSFinal.SpinNorm.tile_duo
#print axioms KSFinal.SpinNorm.fit_diff
#print axioms KSFinal.SpinNorm.fit_duo

-- KSFinalSnStack
#print axioms KSFinal.SpinNorm.tight_zero
#print axioms KSFinal.SpinNorm.tight_six
#print axioms KSFinal.SpinNorm.mass_times
#print axioms KSFinal.SpinNorm.Tight.times

-- KSFinalSnPeak
#print axioms KSFinal.SpinNorm.peak
#print axioms KSFinal.SpinNorm.tower

-- KSFinalSnExact
#print axioms KSFinal.SpinNorm.positive
#print axioms KSFinal.SpinNorm.nonneg
#print axioms KSFinal.SpinNorm.balance_recipe
#print axioms KSFinal.SpinNorm.minimum_and_degree

-- KSFinalSnEdge
#print axioms KSFinal.SpinNorm.total_le_mass
#print axioms KSFinal.SpinNorm.mass_le_total_neg
#print axioms KSFinal.SpinNorm.Cup.four
#print axioms KSFinal.SpinNorm.allFour
#print axioms KSFinal.SpinNorm.firstTwo
#print axioms KSFinal.SpinNorm.sharp_on_three

-- KSFinalSnVisible
#print axioms KSFinal.SpinNorm.observed
#print axioms KSFinal.SpinNorm.total_four
#print axioms KSFinal.SpinNorm.observed_iff
#print axioms KSFinal.SpinNorm.observed_recipe
#print axioms KSFinal.SpinNorm.missing_source

-- KSFinalSnProbe
#print axioms KSFinal.SpinNorm.span_detects
#print axioms KSFinal.SpinNorm.Pair
#print axioms KSFinal.SpinNorm.Double
#print axioms KSFinal.SpinNorm.pairDot
#print axioms KSFinal.SpinNorm.measure
#print axioms KSFinal.SpinNorm.mixed
#print axioms KSFinal.SpinNorm.mixed_add
#print axioms KSFinal.SpinNorm.mixed_scale
#print axioms KSFinal.SpinNorm.mixed_symm
#print axioms KSFinal.SpinNorm.mixed_self
#print axioms KSFinal.SpinNorm.probe_two

-- KSFinalSnSparse
#print axioms KSFinal.SpinNorm.sparse_witness
#print axioms KSFinal.SpinNorm.trial_count

-- KSFinalSnShared
#print axioms KSFinal.SpinNorm.shared

-- KSFinalSnTwo
#print axioms KSFinal.SpinNorm.perp
#print axioms KSFinal.SpinNorm.wedge
#print axioms KSFinal.SpinNorm.wedge_reverse
#print axioms KSFinal.SpinNorm.pair_injective
#print axioms KSFinal.SpinNorm.orbit_separates
#print axioms KSFinal.SpinNorm.readRow
#print axioms KSFinal.SpinNorm.read_value
#print axioms KSFinal.SpinNorm.read_nonzero
#print axioms KSFinal.SpinNorm.two_probes

-- KSFinalSnBlocks
#print axioms KSFinal.SpinNorm.dot_range
#print axioms KSFinal.SpinNorm.dot_kernel
#print axioms KSFinal.SpinNorm.joint_outputs

-- KSFinalSnOrbit
#print axioms KSFinal.SpinNorm.aSign
#print axioms KSFinal.SpinNorm.bSign
#print axioms KSFinal.SpinNorm.rAct
#print axioms KSFinal.SpinNorm.jAct
#print axioms KSFinal.SpinNorm.d4_action
#print axioms KSFinal.SpinNorm.a_orbits
#print axioms KSFinal.SpinNorm.b_orbits
#print axioms KSFinal.SpinNorm.pairs_cross
#print axioms KSFinal.SpinNorm.overlap
#print axioms KSFinal.SpinNorm.two_frames
#print axioms KSFinal.SpinNorm.four_cross
