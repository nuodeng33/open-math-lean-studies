module

public import LogRank.JadeInput
public import LogRank.JadeParallel
public import LogRank.JetAdvCost

/-! Remove the component along a unit-ball vector. The direction can also be zero. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cinder

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev

variable {I : Type} [Fintype I] {a : I → ℝ}

theorem remove_short [DecidableEq I] (ha : en a ≤ 1) :
    Contractive ((1 : Matrix I I ℝ) - vecMulVec a a) := by
  intro x
  change en _ ≤ en x
  have he : vecMulVec a a *ᵥ x = (a ⬝ᵥ x) • a := by
    funext i
    simp only [mulVec,dotProduct,vecMulVec_apply,Pi.smul_apply,smul_eq_mul,sum_mul]
    exact sum_congr rfl fun _ _ => by ring
  rw [sub_mulVec,one_mulVec,he,en_sub,en_factor,dotProduct_smul,
    smul_eq_mul,dotProduct_comm x a]
  linarith only [mul_le_of_le_one_right (sq_nonneg (a ⬝ᵥ x)) ha, sq_nonneg (a ⬝ᵥ x)]

theorem column_short {D : Matrix I I ℝ} (hD : Contractive D) (i : I) :
    en (D.col i) ≤ 1 := by
  have hx : en (Pi.single i 1 : I → ℝ) = 1 := by
    simp [en_sum,Pi.single_apply]
  have hv : D *ᵥ Pi.single i 1 = D.col i := by
    ext j
    simp [mulVec,dotProduct,Pi.single_apply,Matrix.col]
  rw [← hv]
  exact (hD (Pi.single i 1)).trans_eq hx

theorem kill_row [DecidableEq I] (C : Matrix I I ℝ) (j i : I) :
    let a := Fold.ray (C j)
    (C * (1 - vecMulVec a a)) j i = 0 := by
  dsimp only
  rw [Matrix.mul_sub,Matrix.mul_one,Matrix.mul_vecMulVec,Matrix.sub_apply,vecMulVec_apply]
  change C j i - (C j ⬝ᵥ Fold.ray (C j)) * Fold.ray (C j) i = 0
  rw [Fold.ray_dot]
  exact sub_eq_zero.mpr (congrFun (Jade.expand (C j)) i).symm

end LogRank.Cinder
