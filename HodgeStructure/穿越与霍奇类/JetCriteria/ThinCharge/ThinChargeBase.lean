import Mathlib.LinearAlgebra.Matrix.Kronecker
import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Analysis.Complex.Basic
import Mathlib.LinearAlgebra.FiniteDimensional.Lemmas

/-! One graded differential with an arbitrary odd splitting.
The image of the residual projector is given by a factorization
through Y. No orthogonality of that projector is needed. -/

open Matrix
open scoped Kronecker ComplexOrder

noncomputable section
namespace ThinCharge

structure Packet where
  X : Type
  Y : Type
  [fx : Fintype X]
  [fy : Fintype Y]
  [dx : DecidableEq X]
  D : Matrix X X ℂ
  S : Matrix X X ℂ
  h : Matrix X X ℂ
  A : Matrix X Y ℂ
  B : Matrix Y X ℂ

attribute [instance] Packet.fx Packet.fy Packet.dx

namespace Packet

def proj (p : Packet) := p.A * p.B

structure Good (p : Packet) : Prop where
  dd : p.D * p.D = 0
  ss : p.S * p.S = 1
  starS : p.Sᴴ = p.S
  sd : p.S * p.D = -(p.D * p.S)
  sh : p.S * p.h = -(p.h * p.S)
  pd : p.proj * p.D = 0
  dp : p.D * p.proj = 0
  ps : p.proj * p.S = p.S * p.proj
  split : p.D * p.h + p.h * p.D + p.proj = 1

theorem of_split {p : Packet} (dd : p.D * p.D = 0)
    (ss : p.S * p.S = 1) (starS : p.Sᴴ = p.S)
    (sd : p.S * p.D = -(p.D * p.S)) (sh : p.S * p.h = -(p.h * p.S))
    (dhd : p.D * p.h * p.D = p.D)
    (ab : p.A * p.B = 1 - (p.D * p.h + p.h * p.D)) : p.Good := by
  have pp : p.proj = 1 - (p.D * p.h + p.h * p.D) := ab
  refine ⟨dd, ss, starS, sd, sh, ?_, ?_, ?_, ?_⟩
  · rw [pp, sub_mul, one_mul, add_mul, dhd, Matrix.mul_assoc p.h, dd,
      Matrix.mul_zero, add_zero, sub_self]
  · rw [pp, mul_sub, mul_one, mul_add, ← Matrix.mul_assoc p.D, dd, Matrix.zero_mul,
      ← Matrix.mul_assoc, dhd, zero_add, sub_self]
  · rw [pp, sub_mul, one_mul, mul_sub, mul_one, add_mul, mul_add,
      ← Matrix.mul_assoc p.S, ← Matrix.mul_assoc p.S, sd, sh, Matrix.neg_mul,
      Matrix.neg_mul, Matrix.mul_assoc p.D p.S, Matrix.mul_assoc p.h p.S,
      sd, sh, Matrix.mul_neg, Matrix.mul_neg, neg_neg, neg_neg,
      ← Matrix.mul_assoc, ← Matrix.mul_assoc]
  · rw [pp, add_sub_cancel]

end Packet
end ThinCharge
