import KSFinalBudgetCheck
import KSFinalLContrast
import KSFinalYFixed

-- KSFinalLSlices
#print axioms KSFinal.Low.Ix
#print axioms KSFinal.Low.slab
#print axioms KSFinal.Low.slab_val
#print axioms KSFinal.Low.ext_slab
#print axioms KSFinal.Low.rev
#print axioms KSFinal.Low.rev_val
#print axioms KSFinal.Low.rev_twice
#print axioms KSFinal.Low.row
#print axioms KSFinal.Low.slab_row
#print axioms KSFinal.Low.row_val
#print axioms KSFinal.Low.rev_rotation
#print axioms KSFinal.Low.row_swap
#print axioms KSFinal.Low.row_comm
#print axioms KSFinal.Low.fixed
#print axioms KSFinal.Low.symmetric
#print axioms KSFinal.Low.alternating

-- KSFinalLParity
#print axioms KSFinal.Low.even_of_two
#print axioms KSFinal.Low.odd_of_three
#print axioms KSFinal.Low.twice
#print axioms KSFinal.Low.pair_image
#print axioms KSFinal.Low.square_pair
#print axioms KSFinal.Low.cube_pair
#print axioms KSFinal.Low.cube_row

-- KSFinalLSeparate
#print axioms KSFinal.Low.double
#print axioms KSFinal.Low.slice_vanish
#print axioms KSFinal.Low.skew_D₂
#print axioms KSFinal.Low.skew_slab
#print axioms KSFinal.Low.skew_double
#print axioms KSFinal.Low.double_symmetric

-- KSFinalLRestore
#print axioms KSFinal.Low.alternated
#print axioms KSFinal.Low.alt_val
#print axioms KSFinal.Low.alt_omega
#print axioms KSFinal.Low.fixed_coord
#print axioms KSFinal.Low.double_val
#print axioms KSFinal.Low.restore

-- KSFinalLProducts
#print axioms KSFinal.Low.outer
#print axioms KSFinal.Low.crossed_products
#print axioms KSFinal.Low.expand_table
#print axioms KSFinal.Low.projection
#print axioms KSFinal.Low.pair_factor
#print axioms KSFinal.Low.factor_mem
#print axioms KSFinal.Low.common
#print axioms KSFinal.Low.double_recovery

-- KSFinalLDerivative
#print axioms KSFinal.Low.turn
#print axioms KSFinal.Low.fixed_iff
#print axioms KSFinal.Low.product_entry
#print axioms KSFinal.Low.prod_scale
#print axioms KSFinal.Low.prod_comm
#print axioms KSFinal.Low.sym_half
#print axioms KSFinal.Low.alternating_half
#print axioms KSFinal.Low.derivative_entry
#print axioms KSFinal.Low.derivative_half
#print axioms KSFinal.Low.fixed_half

-- KSFinalLKernel
#print axioms KSFinal.Low.Real8
#print axioms KSFinal.Low.lin_norm
#print axioms KSFinal.Low.nonpos_zero
#print axioms KSFinal.Low.null_no

-- KSFinalLRational
#print axioms KSFinal.Low.B
#print axioms KSFinal.Low.B_symm
#print axioms KSFinal.Low.B_axis
#print axioms KSFinal.Low.B_separates
#print axioms KSFinal.Low.decompose8
#print axioms KSFinal.Low.B_formula
#print axioms KSFinal.Low.B_cast
#print axioms KSFinal.Low.orthogonal_four
#print axioms KSFinal.Low.ker_perp
#print axioms KSFinal.Low.ker_regular

-- KSFinalLFrame
#print axioms KSFinal.Low.V4
#print axioms KSFinal.Low.Pair8
#print axioms KSFinal.Low.Block
#print axioms KSFinal.Low.Block.w
#print axioms KSFinal.Low.Block.co
#print axioms KSFinal.Low.Block.perp
#print axioms KSFinal.Low.Block.pairing
#print axioms KSFinal.Low.Block.ker_iff
#print axioms KSFinal.Low.Block.perp_regular
#print axioms KSFinal.Low.Block.perp_dim
#print axioms KSFinal.Low.Block.companion
#print axioms KSFinal.Low.Adapted
#print axioms KSFinal.Low.adapted_exists
#print axioms KSFinal.Low.Adapted.vec
#print axioms KSFinal.Low.Adapted.w
#print axioms KSFinal.Low.Adapted.w_ne
#print axioms KSFinal.Low.Adapted.orthogonal

-- KSFinalLResolution
#print axioms KSFinal.Low.Adapted.assemble
#print axioms KSFinal.Low.Adapted.scan
#print axioms KSFinal.Low.Adapted.scan_assemble
#print axioms KSFinal.Low.Adapted.resolve
#print axioms KSFinal.Low.Adapted.coefficients
#print axioms KSFinal.Low.Adapted.diagonal
#print axioms KSFinal.Low.Adapted.real_axis
#print axioms KSFinal.Low.Adapted.real_resolution
#print axioms KSFinal.Low.Adapted.actual_X
#print axioms KSFinal.Low.Adapted.actual_Y

-- KSFinalLTable
#print axioms KSFinal.Low.Block.letter
#print axioms KSFinal.Low.Block.blade
#print axioms KSFinal.Low.Block.pack
#print axioms KSFinal.Low.Block.letter_chi
#print axioms KSFinal.Low.Block.skew
#print axioms KSFinal.Low.Block.square
#print axioms KSFinal.Low.Block.anti
#print axioms KSFinal.Low.Block.frame
#print axioms KSFinal.Low.Block.sym_pack
#print axioms KSFinal.Low.Block.alt_pack

-- KSFinalLChange
#print axioms KSFinal.Low.Adapted.blade_expansion
#print axioms KSFinal.Low.Adapted.sum_four
#print axioms KSFinal.Low.Adapted.invariant_pair
#print axioms KSFinal.Low.Adapted.frame_packet
#print axioms KSFinal.Low.Adapted.full_packet

-- KSFinalLSpin
#print axioms KSFinal.Low.Block.g
#print axioms KSFinal.Low.Block.g_chi
#print axioms KSFinal.Low.Block.d_axis
#print axioms KSFinal.Low.Block.d_first
#print axioms KSFinal.Low.Block.d_last
#print axioms KSFinal.Low.Block.d_other
#print axioms KSFinal.Low.Block.pack_fixed

-- KSFinalLVolume
#print axioms KSFinal.Low.letters4
#print axioms KSFinal.Low.shuffled
#print axioms KSFinal.Low.Block.vol
#print axioms KSFinal.Low.Block.disc
#print axioms KSFinal.Low.Block.disc_ne
#print axioms KSFinal.Low.Block.vol_sq
#print axioms KSFinal.Low.Block.perm_word
#print axioms KSFinal.Low.Block.vol_anti
#print axioms KSFinal.Low.Block.vol_compat
#print axioms KSFinal.Low.Block.vol_fixed
#print axioms KSFinal.Low.Block.vol_comm
#print axioms KSFinal.Low.Block.vol_pair
#print axioms KSFinal.Low.Block.vol_pair_fixed
#print axioms KSFinal.Low.Block.slab_fixed

-- KSFinalLFull
#print axioms KSFinal.Low.Adapted.pX
#print axioms KSFinal.Low.Adapted.pY
#print axioms KSFinal.Low.Adapted.spin_sum
#print axioms KSFinal.Low.Adapted.real_period
#print axioms KSFinal.Low.Adapted.commuting
#print axioms KSFinal.Low.Adapted.common_of_spin
#print axioms KSFinal.Low.Adapted.moving_mem
#print axioms KSFinal.Low.Adapted.fixed_type

-- KSFinalLLow
#print axioms KSFinal.Low.square_mem
#print axioms KSFinal.Low.low_omega
#print axioms KSFinal.Low.low_free
#print axioms KSFinal.Low.common_threshold

-- KSFinalLPoint
#print axioms KSFinal.Low.one
#print axioms KSFinal.Low.base_coords
#print axioms KSFinal.Low.fill
#print axioms KSFinal.Low.single_dimension
#print axioms KSFinal.Low.point_low
#print axioms KSFinal.Low.point_threshold
#print axioms KSFinal.Low.law

-- KSFinalLContrast
#print axioms KSFinal.Low.rational
#print axioms KSFinal.Low.individuallyFree
#print axioms KSFinal.Low.individually_of_two
#print axioms KSFinal.Low.sharp_of_all
#print axioms KSFinal.Low.rational_contrast

-- KSFinalCrPatterns
#print axioms KSFinal.Criterion.Mat
#print axioms KSFinal.Criterion.Op
#print axioms KSFinal.Criterion.Four
#print axioms KSFinal.Criterion.sandwich
#print axioms KSFinal.Criterion.collapse
#print axioms KSFinal.Criterion.sand_val
#print axioms KSFinal.Criterion.collapsed
#print axioms KSFinal.Criterion.primitive
#print axioms KSFinal.Criterion.free
#print axioms KSFinal.Criterion.pattern
#print axioms KSFinal.Criterion.forms
#print axioms KSFinal.Criterion.stable
#print axioms KSFinal.Criterion.preserves
#print axioms KSFinal.Criterion.left
#print axioms KSFinal.Criterion.right

-- KSFinalCrNormal
#print axioms KSFinal.Criterion.dual_trace
#print axioms KSFinal.Criterion.invariant
#print axioms KSFinal.Criterion.reverse
#print axioms KSFinal.Criterion.trace
#print axioms KSFinal.Criterion.normal

-- KSFinalCrAlt
#print axioms KSFinal.Criterion.blade
#print axioms KSFinal.Criterion.skewPart
#print axioms KSFinal.Criterion.simple
#print axioms KSFinal.Criterion.switch₁
#print axioms KSFinal.Criterion.switch₂
#print axioms KSFinal.Criterion.antisym
#print axioms KSFinal.Criterion.symPair
#print axioms KSFinal.Criterion.alt
#print axioms KSFinal.Criterion.alt_val
#print axioms KSFinal.Criterion.alt_simple
#print axioms KSFinal.Criterion.alt_switch₁
#print axioms KSFinal.Criterion.alt_switch₂
#print axioms KSFinal.Criterion.alt_square
#print axioms KSFinal.Criterion.Alt
#print axioms KSFinal.Criterion.Alt.cycle
#print axioms KSFinal.Criterion.Alt.anti
#print axioms KSFinal.Criterion.Alt.sym
#print axioms KSFinal.Criterion.Alt.value

-- KSFinalCrKernel
#print axioms KSFinal.Criterion.kernel
#print axioms KSFinal.Criterion.kernel_val
#print axioms KSFinal.Criterion.unpack
#print axioms KSFinal.Criterion.unpack_val
#print axioms KSFinal.Criterion.sand_entry
#print axioms KSFinal.Criterion.kernel_sandwich
#print axioms KSFinal.Criterion.kernel_collapse
#print axioms KSFinal.Criterion.flip_single
#print axioms KSFinal.Criterion.kernel_reverse
#print axioms KSFinal.Criterion.contracted_single
#print axioms KSFinal.Criterion.mask_single
#print axioms KSFinal.Criterion.kernel_read
#print axioms KSFinal.Criterion.retraction

-- KSFinalCrImage
#print axioms KSFinal.Criterion.allowed
#print axioms KSFinal.Criterion.products
#print axioms KSFinal.Criterion.skew_mem
#print axioms KSFinal.Criterion.as_product
#print axioms KSFinal.Criterion.image_free
#print axioms KSFinal.Criterion.free_implies_product
#print axioms KSFinal.Criterion.allowed_add

-- KSFinalCrForward
#print axioms KSFinal.Criterion.read_linear
#print axioms KSFinal.Criterion.readMap
#print axioms KSFinal.Criterion.read_divisor
#print axioms KSFinal.Criterion.product_free
#print axioms KSFinal.Criterion.split_law

-- KSFinalCrJoint
#print axioms KSFinal.Criterion.joint
#print axioms KSFinal.Criterion.horizontal
#print axioms KSFinal.Criterion.joint_iff
#print axioms KSFinal.Criterion.horizontal_rev
#print axioms KSFinal.Criterion.adj_product
#print axioms KSFinal.Criterion.joint_invariant
#print axioms KSFinal.Criterion.allowed_iff
#print axioms KSFinal.Criterion.products_eq
#print axioms KSFinal.Criterion.maps_eq
#print axioms KSFinal.Criterion.arbitrary

-- KSFinalCrTarget
#print axioms KSFinal.Criterion.axis_map
#print axioms KSFinal.Criterion.project_raw
#print axioms KSFinal.Criterion.raw_alt
#print axioms KSFinal.Criterion.project_unpack
#print axioms KSFinal.Criterion.read_projector
#print axioms KSFinal.Criterion.marker_free
#print axioms KSFinal.Criterion.omega_from_target
#print axioms KSFinal.Criterion.observed_alt
#print axioms KSFinal.Criterion.every_family

-- KSFinalCrQuotient
#print axioms KSFinal.Criterion.alternating
#print axioms KSFinal.Criterion.alt_alternating
#print axioms KSFinal.Criterion.sourceSpace
#print axioms KSFinal.Criterion.lowerMap
#print axioms KSFinal.Criterion.raiseMap
#print axioms KSFinal.Criterion.encode
#print axioms KSFinal.Criterion.decode
#print axioms KSFinal.Criterion.splitting
#print axioms KSFinal.Criterion.preserves_independence

-- KSFinalYKernel
#print axioms KSFinal.Layer.basisAt
#print axioms KSFinal.Layer.recombine
#print axioms KSFinal.Layer.ker_inj
#print axioms KSFinal.Layer.unit_coeff
#print axioms KSFinal.Layer.pre_sand
#print axioms KSFinal.Layer.post_sand
#print axioms KSFinal.Layer.slots
#print axioms KSFinal.Layer.all_slots

-- KSFinalYShuffle
#print axioms KSFinal.Layer.exchange₁
#print axioms KSFinal.Layer.exchange₂
#print axioms KSFinal.Layer.exchange₃
#print axioms KSFinal.Layer.exchange_left
#print axioms KSFinal.Layer.exchange_last
#print axioms KSFinal.Layer.exchange_middle
#print axioms KSFinal.Layer.orbit
#print axioms KSFinal.Layer.permutes
#print axioms KSFinal.Layer.alt_closed

-- KSFinalYLayer
#print axioms KSFinal.Layer.linearDepth
#print axioms KSFinal.Layer.tier
#print axioms KSFinal.Layer.no_cost
#print axioms KSFinal.Layer.entry_allow
#print axioms KSFinal.Layer.decode_slot
#print axioms KSFinal.Layer.alt_on_orbit
#print axioms KSFinal.Layer.tier_suffices

-- KSFinalYTrace
#print axioms KSFinal.Layer.trace_kernel
#print axioms KSFinal.Layer.symmetric_test
#print axioms KSFinal.Layer.adj_post
#print axioms KSFinal.Layer.adj_pre
#print axioms KSFinal.Layer.post_fixed
#print axioms KSFinal.Layer.pre_fixed
#print axioms KSFinal.Layer.sand_flip

-- KSFinalYCollapse
#print axioms KSFinal.Layer.horizontal
#print axioms KSFinal.Layer.trace_cheap
#print axioms KSFinal.Layer.pattern_cheap
#print axioms KSFinal.Layer.collapse_pre
#print axioms KSFinal.Layer.collapse_post
#print axioms KSFinal.Layer.pre_pattern
#print axioms KSFinal.Layer.post_pattern

-- KSFinalYExact
#print axioms KSFinal.Layer.unpack_cheap
#print axioms KSFinal.Layer.one_word
#print axioms KSFinal.Layer.one_parallel
#print axioms KSFinal.Layer.one_necessary
#print axioms KSFinal.Layer.characterisation

-- KSFinalYBalance
#print axioms KSFinal.Layer.Index
#print axioms KSFinal.Layer.RealMat
#print axioms KSFinal.Layer.pair
#print axioms KSFinal.Layer.trace_pair
#print axioms KSFinal.Layer.dual
#print axioms KSFinal.Layer.invariant_pair
#print axioms KSFinal.Layer.slot
#print axioms KSFinal.Layer.readSlot
#print axioms KSFinal.Layer.invariant₄
#print axioms KSFinal.Layer.pair_add
#print axioms KSFinal.Layer.slot_one
#print axioms KSFinal.Layer.slot_two
#print axioms KSFinal.Layer.balanced

-- KSFinalYPeriod
#print axioms KSFinal.Layer.read_actual
#print axioms KSFinal.Layer.dual_inv
#print axioms KSFinal.Layer.horizontal_actual
#print axioms KSFinal.Layer.passes
#print axioms KSFinal.Layer.actual_layer

-- KSFinalYTarget
#print axioms KSFinal.Layer.free_after
#print axioms KSFinal.Layer.depth
#print axioms KSFinal.Layer.known
#print axioms KSFinal.Layer.target_from_read
#print axioms KSFinal.Layer.projector

-- KSFinalYObservable
#print axioms KSFinal.Layer.R4
#print axioms KSFinal.Layer.delta
#print axioms KSFinal.Layer.inv_iff
#print axioms KSFinal.Layer.sum4
#print axioms KSFinal.Layer.join₂
#print axioms KSFinal.Layer.join₂_delta
#print axioms KSFinal.Layer.square_delta
#print axioms KSFinal.Layer.delta_sum

-- KSFinalYWeight
#print axioms KSFinal.Layer.standard
#print axioms KSFinal.Layer.skew_derivative
#print axioms KSFinal.Layer.pair_derivative
#print axioms KSFinal.Layer.omega_derivative
#print axioms KSFinal.Layer.chi_derivative
#print axioms KSFinal.Layer.omega_passes
#print axioms KSFinal.Layer.raw_passes

-- KSFinalYFixed
#print axioms KSFinal.Layer.includes_original
#print axioms KSFinal.Layer.raw_turns
#print axioms KSFinal.Layer.source_observation
