import KSFullCurvaturePull

namespace KSTorus
open KSClifford KSEnergy
open scoped Matrix
noncomputable section
variable {N : Type*} [Fintype N] [DecidableEq N]
    {G B J K X Y : Mat ℝ N} {r : ℝ}

theorem adaptedTransfer (h : Adapted G J B) (e : Y*K = J*Y) (k : K*K = -1) :
    Adapted (Yᵀ * G * Y) K (Yᵀ * B * Y) := by
  refine ⟨?_,k,?_,?_⟩
  · rw [Matrix.transpose_mul,Matrix.transpose_mul,Matrix.transpose_transpose,h.symm,
      Matrix.mul_assoc]
  · rw [Matrix.mul_assoc,e,←Matrix.mul_assoc,Matrix.mul_assoc Yᵀ,h.inverse,mul_neg,neg_mul]
  have t : Kᵀ * Yᵀ = Yᵀ * Jᵀ := by rw [←Matrix.transpose_mul,e,Matrix.transpose_mul]
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,t,Matrix.mul_assoc Yᵀ,h.dual]

omit [DecidableEq N] in
theorem energyPull (G Y F : Mat ℝ N) :
    energy (Yᵀ*G*Y) F = energy G (Y*F*Yᵀ) := by
  rw [energy,energy,scalar,scalar,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_transpose]
  have e : G * (Y * (Fᵀ * Yᵀ)) * G * (Y*F*Yᵀ) =
      (G * Y * Fᵀ * Yᵀ * G * Y * F) * Yᵀ := by simp only [Matrix.mul_assoc]
  rw [e,Matrix.trace_mul_comm _ Yᵀ]
  simp only [Matrix.mul_assoc]

theorem injection (h : X*Y = r • (1:Mat ℝ N)) (hr : r ≠ 0)
    (F : Mat ℝ N) (u : Y * F * Yᵀ = 0) : F = 0 := by
  have k := congrArg (fun A => X * A * Xᵀ) u
  rw [←Matrix.mul_assoc,←Matrix.mul_assoc,h,smul_mul_assoc,one_mul,Matrix.mul_assoc,
    ←Matrix.transpose_mul,h,Matrix.transpose_smul,Matrix.transpose_one,mul_smul_comm,mul_one,
    mul_zero,zero_mul] at k
  exact (smul_eq_zero.mp ((smul_eq_zero.mp k).resolve_left hr)).resolve_left hr

theorem goodTransfer (g : faithful G) (h : X*Y = r • (1:Mat ℝ N)) (hr : r ≠ 0) :
    faithful (Yᵀ*G*Y) := by
  intro F e
  rw [energyPull]
  exact g _ (fun w => e (injection h hr F w))

theorem positivityTransfer (g : metricPositive G) (h : X*Y = r • (1:Mat ℝ N)) (hr : r ≠ 0) :
    metricPositive (Yᵀ*G*Y) := by
  intro x hx
  rw [congruence]
  apply g
  intro w
  have t := congrArg (X *ᵥ ·) w
  rw [Matrix.mulVec_mulVec,h,Matrix.smul_mulVec,Matrix.one_mulVec,Matrix.mulVec_zero] at t
  exact hx ((smul_eq_zero.mp t).resolve_left hr)

theorem traceTransfer (h : Y*X = r • (1:Mat ℝ N)) (F : Mat ℝ N) :
    (Yᵀ * B * Y * (X*F*Xᵀ)).trace = r^2 * (B*F).trace := by
  have z : Yᵀ * B * Y * (X*F*Xᵀ) = Yᵀ * (B * (Y*X) * F * Xᵀ) := by
    simp only [Matrix.mul_assoc]
  rw [z,Matrix.trace_mul_comm Yᵀ,Matrix.mul_assoc _ Xᵀ,←Matrix.transpose_mul,h,
    Matrix.transpose_smul,Matrix.transpose_one,mul_smul_comm,mul_one,mul_smul_comm,
    mul_one,smul_mul_assoc,smul_smul,Matrix.trace_smul,smul_eq_mul,pow_two]

theorem primitiveTransfer (h : Y*X = r • (1:Mat ℝ N)) (e : X*J = K*X)
    {F : Mat ℝ N} (f : primitive J B F) : primitive K (Yᵀ*B*Y) (X*F*Xᵀ) := by
  constructor
  · have k : Xᵀ * Kᵀ = Jᵀ * Xᵀ := by rw [←Matrix.transpose_mul,←e,Matrix.transpose_mul]
    rw [turn,←Matrix.mul_assoc,←Matrix.mul_assoc,←e,Matrix.mul_assoc _ _ Kᵀ,
       k,←Matrix.mul_assoc,Matrix.mul_assoc X,Matrix.mul_assoc X]
    change X * turn J F * _ = _
    rw [f.1]
  rw [traceTransfer h,f.2,mul_zero]

end
end KSTorus
