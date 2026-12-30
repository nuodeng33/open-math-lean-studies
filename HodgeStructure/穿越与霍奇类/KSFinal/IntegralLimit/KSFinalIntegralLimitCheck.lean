import KSFinalIlSymplectic

-- KSFinalIlCode
#print axioms KSFinal.IntegralLimit.shift
#print axioms KSFinal.IntegralLimit.gate
#print axioms KSFinal.IntegralLimit.oneOut
#print axioms KSFinal.IntegralLimit.swapD
#print axioms KSFinal.IntegralLimit.Expr
#print axioms KSFinal.IntegralLimit.Expr.add
#print axioms KSFinal.IntegralLimit.Expr.relax
#print axioms KSFinal.IntegralLimit.shift_anti
#print axioms KSFinal.IntegralLimit.Expr.val

-- KSFinalIlBranch
#print axioms KSFinal.IntegralLimit.Expr.pin
#print axioms KSFinal.IntegralLimit.Expr.diff

-- KSFinalIlTests
#print axioms KSFinal.IntegralLimit.Tests
#print axioms KSFinal.IntegralLimit.Tests.eval
#print axioms KSFinal.IntegralLimit.Expr.tests
#print axioms KSFinal.IntegralLimit.swapD_sub
#print axioms KSFinal.IntegralLimit.Tests.sub
#print axioms KSFinal.IntegralLimit.Tests.trim

-- KSFinalIlSetup
#print axioms KSFinal.IntegralLimit.branch
#print axioms KSFinal.IntegralLimit.swapD_branch
#print axioms KSFinal.IntegralLimit.rem_card
#print axioms KSFinal.IntegralLimit.insert_next
#print axioms KSFinal.IntegralLimit.branch_arg
#print axioms KSFinal.IntegralLimit.next_set
#print axioms KSFinal.IntegralLimit.Tests.branch

-- KSFinalIlResidual
#print axioms KSFinal.IntegralLimit.NullSlice
#print axioms KSFinal.IntegralLimit.NullSlice.diff
#print axioms KSFinal.IntegralLimit.diff_val
#print axioms KSFinal.IntegralLimit.low_value
#print axioms KSFinal.IntegralLimit.high_value

-- KSFinalIlShift
#print axioms KSFinal.IntegralLimit.low_shift
#print axioms KSFinal.IntegralLimit.high_shift

-- KSFinalIlPatch
#print axioms KSFinal.IntegralLimit.OnSlice
#print axioms KSFinal.IntegralLimit.Expr.erase
#print axioms KSFinal.IntegralLimit.OnSlice.low
#print axioms KSFinal.IntegralLimit.OnSlice.high

-- KSFinalIlRebuild
#print axioms KSFinal.IntegralLimit.Tests.rebuild
#print axioms KSFinal.IntegralLimit.Tests.congr
#print axioms KSFinal.IntegralLimit.slice_iff

-- KSFinalIlAtoms
#print axioms KSFinal.IntegralLimit.atom
#print axioms KSFinal.IntegralLimit.Polynomial
#print axioms KSFinal.IntegralLimit.gate_atom
#print axioms KSFinal.IntegralLimit.Polynomial.select
#print axioms KSFinal.IntegralLimit.Expr.poly
#print axioms KSFinal.IntegralLimit.atom_expr
#print axioms KSFinal.IntegralLimit.Polynomial.expr
#print axioms KSFinal.IntegralLimit.integer_slice

-- KSFinalIlLayer
#print axioms KSFinal.IntegralLimit.Expr.constant
#print axioms KSFinal.IntegralLimit.top_recovery
#print axioms KSFinal.IntegralLimit.top_zero
#print axioms KSFinal.IntegralLimit.paired
#print axioms KSFinal.IntegralLimit.paired_anti
#print axioms KSFinal.IntegralLimit.paired_recovery

-- KSFinalIlFrames
#print axioms KSFinal.IntegralLimit.paired_difference
#print axioms KSFinal.IntegralLimit.Frames
#print axioms KSFinal.IntegralLimit.Obeys
#print axioms KSFinal.IntegralLimit.Tests.add

-- KSFinalIlWitness
#print axioms KSFinal.IntegralLimit.Obeys.tests
#print axioms KSFinal.IntegralLimit.Obeys.reconstruct
#print axioms KSFinal.IntegralLimit.Obeys.leading
#print axioms KSFinal.IntegralLimit.Obeys.mixed

-- KSFinalIlSymplectic
#print axioms KSFinal.IntegralLimit.Rules
#print axioms KSFinal.IntegralLimit.Rules.expansion
#print axioms KSFinal.IntegralLimit.symplectic_reconstruction
