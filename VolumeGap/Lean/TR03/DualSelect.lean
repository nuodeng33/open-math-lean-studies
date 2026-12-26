module

public import TR03.DualRun
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Selection of a common weighted set for two real decompositions of the
identity. We use a double barrier as in the deterministic sparsification
argument of Boutsidis, Drineas and Magdon-Ismail (2011). -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Dual
open Matrix Finset
variable {ι κ ν : Type*} [Fintype ι] [DecidableEq ι] [Fintype κ] [DecidableEq κ]
    [Fintype ν] [DecidableEq ν] {A : Sq ι} {B : Sq κ}

variable {m r : ℕ}

def selectRows (f : Fin m → ν) (w : Fin m → ℝ) (r : ℕ) : Matrix (Fin m) ν ℝ :=
  Matrix.of fun j i => if f j = i then Real.sqrt (w j / (8 * r)) else 0

omit [Fintype ι] [DecidableEq ι] in
theorem select_mul (X : Matrix ν ι ℝ) (f : Fin m → ν) (w : Fin m → ℝ) (j : Fin m) (i : ι) :
    (selectRows f w r * X) j i = Real.sqrt (w j / (8*r)) * X (f j) i := by
  simp [selectRows,Matrix.mul_apply,ite_mul]

omit [Fintype ι] [DecidableEq ι] in
theorem select_gram (X : Matrix ν ι ℝ) (f : Fin m → ν) {w : Fin m → ℝ}
    (hw : Positive w) (r : ℕ) :
    (selectRows f w r * X)ᵀ * (selectRows f w r * X) =
    (8*(r:ℝ))⁻¹ • acc X f w := by
  ext i j
  rw [Matrix.mul_apply,acc,Matrix.smul_apply,Matrix.sum_apply,smul_eq_mul,mul_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [transpose_apply,select_mul,select_mul,Matrix.smul_apply,smul_eq_mul,vecMulVec_apply]
  have he := Real.sq_sqrt (div_nonneg (hw a).le (show (0:ℝ) ≤ 8*r by positivity))
  rw [mul_mul_mul_comm,← sq,he,div_eq_mul_inv]
  ring

/-- Both bounds hold for the very same weighted coordinate readings. -/
theorem chooseRows [Nonempty ι] [Nonempty κ] {X : Matrix ν ι ℝ} {Y : Matrix ν κ ℝ}
    (hx : Xᵀ*X=1) (hy : Yᵀ*Y=1) (hr : Fintype.card ι = r) (hk : Fintype.card κ = 2*r) :
    ∃ f : Fin (2*r) → ν, ∃ w : Fin (2*r) → ℝ,
    let S := selectRows f w r
    ((12:ℝ) • ((S*X)ᵀ*(S*X)) - 1).PosDef ∧
      ((4:ℝ) • (1:Sq κ) - (S*Y)ᵀ*(S*Y)).PosDef := by
  obtain ⟨f,w,hw,hl,hu,_,_⟩ := run hx hy hr hk (2*r)
  have hp : (0:ℝ) < r := Nat.cast_pos.mpr (hr ▸ Fintype.card_pos (α := ι))
  have hs : (0:ℝ) < 8*r := by positivity
  refine ⟨f,w,?_⟩
  dsimp only
  rw [select_gram X f hw,select_gram Y f hw]
  constructor
  · have hc : (12:ℝ) * (8*(r:ℝ))⁻¹ * low r (2*r) = -1 := by
      unfold low
      push_cast
      field_simp
      ring
    have hd := hl.smul (show (0:ℝ) < 12 * (8*(r:ℝ))⁻¹ by positivity)
    rw [smul_add,smul_smul,hc,neg_one_smul,add_comm,← sub_eq_add_neg] at hd
    rwa [smul_smul]
  · have hc : (8*(r:ℝ))⁻¹ * high r (2*r) = 4 := by
      unfold high
      push_cast
      field_simp
      ring
    have hd := hu.smul (inv_pos.mpr hs)
    rwa [smul_sub,smul_smul,hc] at hd

end TR03.Dual
