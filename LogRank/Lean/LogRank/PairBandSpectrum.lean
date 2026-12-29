module

public import LogRank.PairBandProjection

/-! Choose the same eigenbasis for a spectral projection, its complementary cut, and a local inverse. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairBand

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real Moment JointPick PairLaw BinaryGrowth
variable {a b c p δ ε t α β μ : ℝ}

variable [Fintype Z] {P Q M : Matrix Z Z ℝ} {z : Matrix X Z ℝ}

namespace Spectrum
variable (V : StatePick.View M) {d : Z → ℝ}

theorem symmetric (d : Z → ℝ) : (rebuild V.O d)ᵀ = rebuild V.O d := by
  simp only [rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem scalar (a : ℝ) : rebuild V.O (fun _ => a) = a • (1 : Matrix Z Z ℝ) := by
  rw [rebuild,show diagonal (fun _ : Z => a) = a • (1 : Matrix Z Z ℝ) by
    ext i j; by_cases h : i = j <;> simp [h],Matrix.mul_smul,Matrix.mul_one,
    Matrix.smul_mul,V.left]

theorem trace (d : Z → ℝ) : (rebuild V.O d).trace = ∑ i, d i := by
  rw [rebuild,Matrix.trace_mul_comm,← Matrix.mul_assoc,V.right,Matrix.one_mul,trace_diagonal]

theorem cap (h : ∀ i, d i ≤ a) : limit (rebuild V.O d) a := by
  have hp : (a • (1 : Matrix Z Z ℝ)-rebuild V.O d).PosSemidef := by
    rw [← scalar V,rebuild_sub]
    exact build_pos _ fun i => sub_nonneg.mpr (h i)
  intro v
  have hh := (posSemidef_iff_dotProduct_mulVec.mp hp).2 v
  rw [star_trivial,sub_mulVec,smul_mulVec,one_mulVec,dotProduct_sub,dotProduct_smul,
    smul_eq_mul] at hh
  exact sub_nonneg.mp hh

def blockOf (S : Finset Z) := rebuild V.O (PairLaw.ind S)

theorem proj (S : Finset Z) : Ortho (blockOf V S) := by
  refine ⟨symmetric _ _,?_⟩
  rw [blockOf,build_prod V.right]
  congr 1
  funext i
  simp [PairLaw.ind]

theorem size (S : Finset Z) : ((blockOf V S).rank:ℝ) = S.card := by
  rw [← OrthogonalBound.trace _ (proj V S).sq,blockOf,trace]
  simp [PairLaw.ind]

theorem part (S : Finset Z) : (blockOf V S * M).trace = ∑ i ∈ S, V.d i := by
  conv => lhs; arg 1; rhs; rw [V.eq]
  rw [blockOf,build_prod V.right,trace]
  simp [PairLaw.ind,ite_mul]

theorem sandwich (d : Z → ℝ) :
    rebuild V.O d * M * rebuild V.O d = rebuild V.O (fun i => d i * V.d i * d i) := by
  conv => lhs; lhs; rhs; rw [V.eq]
  rw [build_prod V.right,build_prod V.right]

theorem low (S : Finset Z) (ha : 0 ≤ a) (h : ∀ i ∈ S, V.d i ≤ a) :
    limit (blockOf V S * M * blockOf V S) a := by
  rw [blockOf,sandwich]
  apply cap V
  intro i
  by_cases hi : i ∈ S
  · simpa [ind,hi] using h i hi
  simpa [ind,hi] using ha

end Spectrum

end LogRank.PairBand
