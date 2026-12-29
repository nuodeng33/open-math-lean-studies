module

public import LogRank.RootSelectMeasure
public import LogRank.PairBandGram

/-! Rotate the actual column list and produce the weighted list required by the single-test bound. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {z : Matrix Y I ℝ} {S T : Finset Y}

def mode (z : Matrix Y I ℝ) (T : Finset Y) (y : Y) :=
  (view z T).Oᵀ *ᵥ z y

def coeff (z : Matrix Y I ℝ) (T : Finset Y) (y : Y) (i : I) :=
  mode z T y i / roots (view z T) i

def data (z : Matrix Y I ℝ) (T : Finset Y) : Matrix ↥T I ℝ :=
  Matrix.of fun y => coeff z T y

theorem weighted_mode (z : Matrix Y I ℝ) (T : Finset Y) (y : Y) (i : I) :
    (axis (view z T) *ᵥ z y) i = √(roots (view z T) i) * coeff z T y i := by
  rw [axis,← mulVec_mulVec,mulVec_diagonal,coeff,mode]
  generalize he : roots (view z T) i = r
  have hp : √r * √r = r := Real.mul_self_sqrt (he ▸ roots_nn (view z T) i)
  by_cases hh : r = 0
  · simp [hh]
  have hr : √r ≠ 0 := by intro h; rw [h,zero_mul] at hp; exact hh hp.symm
  field_simp
  rw [← sq] at hp
  rw [hp,mul_comm]

theorem cov (z : Matrix Y I ℝ) (T : Finset Y) (i j : I) :
    (StatePick.avg (Matrix.of (mode z T)) T) i j =
      Moment.avg T (fun y => mode z T y i * mode z T y j) := by
  rw [PairBand.kernel,Moment.covariance,of_apply]
  rfl

theorem diag (z : Matrix Y I ℝ) (T : Finset Y) :
    StatePick.avg (Matrix.of (mode z T)) T = diagonal (view z T).d := by
  let W := view z T
  have hv : rows (Matrix.of (mode z T)) T = rows z T * W.O := by
    ext y i
    change (W.Oᵀ *ᵥ z y) i = (z y ᵥ* W.O) i
    rw [mulVec_transpose]
  have hh : W.Oᵀ * StatePick.avg z T * W.O = diagonal W.d := by
    conv => lhs; lhs; rhs; rw [W.eq,rebuild]
    simp only [← Matrix.mul_assoc,W.right,Matrix.one_mul]
    rw [Matrix.mul_assoc,W.right,Matrix.mul_one]
  rw [← hh]
  simp only [StatePick.avg,hv,transpose_mul,Matrix.mul_smul,Matrix.smul_mul,Matrix.mul_assoc]

theorem aligned (z : Matrix Y I ℝ) (T : Finset Y) :
    RootPrice.Aligned (roots (view z T)) (data z T) := by
  intro i j
  have he := (cov z T i j).symm
  rw [diag,diagonal_apply] at he
  simp only [data,of_apply,coeff,div_mul_div_comm]
  rw [restricted T (fun y => mode z T y i * mode z T y j /
    (roots (view z T) i * roots (view z T) j)),show Moment.avg T (fun y =>
    mode z T y i * mode z T y j / (roots (view z T) i * roots (view z T) j)) =
      Moment.avg T (fun y => mode z T y i * mode z T y j) /
        (roots (view z T) i * roots (view z T) j) from by
          simp only [div_eq_mul_inv,Moment.avg,← Finset.sum_mul]
          ring,he]
  split
  · subst j
    rw [← cube (view z T) i]
    by_cases h : roots (view z T) i = 0
    · simp [h]
    field_simp
  · simp

end LogRank.RootSelect
