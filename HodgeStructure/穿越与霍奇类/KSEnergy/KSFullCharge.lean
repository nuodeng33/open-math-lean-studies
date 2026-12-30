import KSFullDefect

namespace KSClifford.System
open Finset KSEnergy KSSpectrum
open scoped Matrix
noncomputable section

variable {I N : Type*} [Fintype N] [DecidableEq N] [Fintype I] [DecidableEq I]
variable (F : System ℝ I N)

/-- Contravariant Kähler matrix at a unit normal. -/
def invPlane (a : I → ℝ) := F.dual * F.vec a

theorem inversePlane (a : I → ℝ) (ha : F.dot a a = 1) :
    F.plane a * F.invPlane a = 1 ∧ F.invPlane a * F.plane a = 1 := by
  constructor
  · rw [plane,invPlane,Matrix.mul_assoc,←Matrix.mul_assoc F.χ,
      F.inverse,one_mul,F.vecSquare,ha,one_smul]
  rw [plane,invPlane,Matrix.mul_assoc,←Matrix.mul_assoc (F.vec a),
    F.vecSquare,ha,one_smul,one_mul,F.inverse']

omit [DecidableEq I] in
theorem invPlaneSkew (a : I → ℝ) : (F.invPlane a)ᵀ = -F.invPlane a :=
  F.goodSum (fun i => a i • F.E i) univ (fun i => F.goodSmul _ (F.goodE i))

omit [Fintype I] [DecidableEq I] in
theorem zeroTraceAxis (i j : I) (h : i ≠ j) : (F.E i).trace = 0 := by
  have e : F.E j * F.E i * F.E j = -(F.ν j • F.E i) := by
    rw [F.anti j i (Ne.symm h),neg_mul,Matrix.mul_assoc,F.sq,mul_smul_comm,mul_one]
  have k := congrArg Matrix.trace e
  rw [Matrix.trace_mul_comm _ (F.E j),←Matrix.mul_assoc,F.sq,smul_mul_assoc,one_mul,
    Matrix.trace_neg,Matrix.trace_smul,smul_eq_mul] at k
  apply (mul_eq_zero.mp (show F.ν j * (F.E i).trace = 0 by linarith)).resolve_left (F.nz j)

omit [DecidableEq I] in
theorem zeroTraceNormal [Nontrivial I] (a : I → ℝ) : (F.vec a).trace = 0 := by
  have z (i : I) : (F.E i).trace = 0 := by
    obtain ⟨j,h⟩ := exists_ne i
    exact F.zeroTraceAxis i j (Ne.symm h)
  simp [vec,Matrix.trace_sum,z]

theorem conNormal (a : I → ℝ) :
    con F.omega (F.invPlane a) = -(((Fintype.card N : ℝ) + (2*Fintype.card I-4)) • F.plane a) := by
  have k := F.formula (F.vec a) (F.invPlaneSkew a)
  have e : (F.signal + band F.reflect) (F.vec a) =
      ((Fintype.card N : ℝ) + (2*Fintype.card I-4)) • F.vec a := by
    simp only [vec,map_sum,map_smul,LinearMap.add_apply,F.signal_axis,F.band_axis,
        add_smul,smul_sum]
    apply sum_congr rfl
    intro i _
    rw [smul_add,smul_comm (a i),smul_comm (a i)]
  rw [e] at k
  change -con F.omega (F.invPlane a) * F.dual = _ at k
  have w := congrArg (fun X : Mat ℝ N => X * F.χ) k
  rw [Matrix.mul_assoc,F.inverse',mul_one,smul_mul_assoc,←plane] at w
  exact neg_eq_iff_eq_neg.mp w

omit [DecidableEq I] in
theorem conNormalChi [Nontrivial I] (a : I → ℝ) :
    con (sq4 F.χ) (F.invPlane a) = (2:ℝ) • F.plane a := by
  have h : F.χ * F.invPlane a = F.vec a := by rw [invPlane,←Matrix.mul_assoc,F.inverse,one_mul]
  rw [conSquare _ _ F.skew (F.invPlaneSkew a),h,F.zeroTraceNormal,neg_zero,zero_smul,
    zero_add,plane]

theorem chargeOmega (a : I → ℝ) (h : F.dot a a = 1) :
    charge F.omega (F.invPlane a) =
     ((Fintype.card N : ℝ) + (2*Fintype.card I-4)) * (Fintype.card N:ℝ) := by
  rw [charge,F.conNormal,mul_neg,mul_smul_comm,(F.inversePlane a h).2,Matrix.trace_neg,
    neg_neg,Matrix.trace_smul,smul_eq_mul,Matrix.trace_one]

theorem chargeChi [Nontrivial I] (a : I → ℝ) (h : F.dot a a = 1) :
    charge (sq4 F.χ) (F.invPlane a) = -2 * (Fintype.card N:ℝ) := by
  rw [charge,F.conNormalChi,mul_smul_comm,(F.inversePlane a h).2,Matrix.trace_smul,
    smul_eq_mul,Matrix.trace_one,neg_mul]

end
end KSClifford.System
