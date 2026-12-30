import KSFullAnchor

namespace KSEnergy
open KSClifford
open scoped Matrix
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

/-- G is the metric on covectors. J acts on covectors.
B is the inverse skew form; its sign is fixed by J and G. -/
structure Adapted (G J B : Mat ℝ N) : Prop where
  symm : Gᵀ = G
  complex : J * J = -1
  inverse : G * J = -B
  dual : Jᵀ * G = B

def scalar (G A H : Mat ℝ N) := (G * Aᵀ * G * H).trace
def energy (G A : Mat ℝ N) := scalar G A A
def charge (q : Tensor ℝ N) (B : Mat ℝ N) := -(B * con q B).trace
def turn (J A : Mat ℝ N) := J * A * Jᵀ

variable {G J B : Mat ℝ N}

omit [DecidableEq N] in
theorem scalarSymm (G A H : Mat ℝ N) (g : Gᵀ = G) :
    scalar G A H = scalar G H A := by
  rw [scalar,←Matrix.trace_transpose,Matrix.transpose_mul,Matrix.transpose_mul,
    Matrix.transpose_mul,Matrix.transpose_transpose,g,←Matrix.mul_assoc,←Matrix.mul_assoc,Matrix.trace_mul_comm _ G,scalar]
  simp only [Matrix.mul_assoc]

omit [DecidableEq N] in
theorem difference (G A H : Mat ℝ N) (g : Gᵀ = G) :
    energy G (A-H) = energy G A + energy G H - 2 * scalar G A H := by
  have e := scalarSymm G H A g
  simp only [energy,scalar,Matrix.transpose_sub,sub_mul,mul_sub,Matrix.trace_sub] at *
  rw [e]
  ring

namespace Adapted
variable (a : Adapted G J B)
include a

theorem skew : Bᵀ = -B := by
  rw [←a.dual,Matrix.transpose_mul,Matrix.transpose_transpose,a.symm]
  exact a.inverse.trans (congrArg Neg.neg a.dual.symm)

theorem isometry : Jᵀ * G * J = G := by
  rw [a.dual,←neg_neg B,←a.inverse,neg_mul,Matrix.mul_assoc,a.complex,mul_neg,mul_one,neg_neg]

theorem invariant (F : Mat ℝ N) : energy G (turn J F) = energy G F := by
  rw [energy,scalar,turn,Matrix.transpose_mul,Matrix.transpose_transpose,Matrix.transpose_mul]
  have h : (G * (J * (Fᵀ * Jᵀ)) * G * (J * F * Jᵀ)) =
      G * J * Fᵀ * (Jᵀ * G * J) * F * Jᵀ := by simp only [Matrix.mul_assoc]
  rw [h,a.isometry,Matrix.trace_mul_comm _ Jᵀ]
  simp only [← Matrix.mul_assoc,a.isometry,energy,scalar]

theorem pairing (F : Mat ℝ N) (hf : Fᵀ = -F) :
    scalar G F (turn J F) = (B * F * B * F).trace := by
  rw [scalar,turn,hf,←Matrix.mul_assoc,Matrix.trace_mul_comm _ Jᵀ]
  simp only [←Matrix.mul_assoc,a.dual,mul_neg,neg_mul]
  rw [Matrix.mul_assoc (B * F) G,a.inverse,mul_neg,neg_mul,neg_neg]

theorem chargeSquare (F : Mat ℝ N) (hf : Fᵀ = -F) :
    charge (sq4 F) B = (B * F).trace ^ 2 - 2 * scalar G F (turn J F) := by
  rw [charge,conSquare F B hf a.skew,mul_add,mul_smul_comm,mul_smul_comm,Matrix.trace_add,
    Matrix.trace_smul,Matrix.trace_smul,smul_eq_mul,smul_eq_mul,Matrix.trace_mul_comm F B,
    a.pairing F hf]
  simp only [Matrix.mul_assoc]
  ring

theorem decomposition (F : Mat ℝ N) (hf : Fᵀ = -F) :
    charge (sq4 F) B + 2 * energy G F =
      (B * F).trace ^ 2 + energy G (F - turn J F) := by
  rw [a.chargeSquare _ hf,difference _ _ _ a.symm,a.invariant]
  ring

end Adapted
end
end KSEnergy
