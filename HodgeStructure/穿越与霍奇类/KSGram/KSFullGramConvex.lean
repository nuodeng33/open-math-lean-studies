import KSFullGramResidual

namespace KSGram
open KSFull KSClifford NineTable Finset
open scoped Matrix
noncomputable section

abbrev Positions := (C × C) ⊕ Unit ⊕ Unit ⊕ Fin 6

def weights : Positions → ℕ
  | .inl _ => 88
  | .inr (.inl _) => 1280
  | .inr (.inr (.inl _)) => 5632
  | .inr (.inr (.inr _)) => 5632

def mixed (u v : V6) := negVec v * negVec u

def pieces (u v : V6) : Positions → M ℝ
  | .inl (i,j) => core A B D (negVec u) (negVec v) (atom i j)
  | .inr (.inl _) => D
  | .inr (.inr (.inl _)) => mixed u v
  | .inr (.inr (.inr i)) => residual u v i

theorem weightsPos (t : Positions) : 0 < weights t := by
  rcases t with t|t|t|t <;> simp [weights]

theorem positions : Fintype.card Positions = 1032 := by simp [Positions,C]

namespace Ortho
variable {u v : V6} (o : Ortho u v)
include o

theorem commonPieces (t : Positions) :
    shared A B (negVec u) (negVec v) (pieces u v t) := by
  rcases t with ⟨i,j⟩|_|_|i
  · exact o.window.coreShared (skewAtom i j)
  · exact o.window.own
  · exact o.window.sharedExtra
  exact o.residualShared i

theorem decomposition : (∑ t : Positions, (weights t:ℝ) • sq4 (pieces u v t)) = zL ℝ := by
  funext a b c d
  simp only [Finset.sum_apply,Pi.smul_apply,smul_eq_mul]
  simp only [Fintype.sum_sum_type,Fintype.sum_prod_type,
    Fintype.sum_unique,pieces,weights,mixed,←mul_sum]
  rw [o.window.coreMass,o.residualMass,overField]
  change _ = -5632 * (fibre ℝ).omega a b c d + -1536 * sq4 D a b c d
  rw [splitOmega]
  norm_num
  ring

end Ortho
end
end KSGram
