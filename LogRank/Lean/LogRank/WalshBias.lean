module

public import LogRank.SelectedVolume

/-! An integral rescaling of the Gram matrix forces a lower
bound on its determinant. This controls the full sum of
absolute first moments, relative to the accepted mass. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Walsh

open Finset Matrix Paths Charts
variable {n d m k r : ℕ} {h : Bits n → Bool} {c : Bits n → ℤ}

variable {A : Type} [Fintype A] [DecidableEq A]

theorem gram (P : Piece h A) (i j : A) :
    ((minor P.row P.col)ᵀ * minor P.row P.col) i j =
    W (values h) (plus (P.col i) (P.col j)) := by
  rw [Matrix.mul_apply,expand]
  have he := P.list (fun x => character x (P.col i) * character x (P.col j))
  unfold total at he
  refine he.trans (sum_congr rfl fun x _ => ?_)
  rw [add_char,symm (P.col i) x,symm (P.col j) x,mul_comm]

theorem det_integral (P : Piece h A) (hh : Gran h d) :
    ∃ z : ℤ, (2:ℝ)^(d*Fintype.card A + 2*P.exp) = 2^(n*Fintype.card A) * z := by
  obtain ⟨c,hc⟩ := hh
  let C : Matrix A A ℤ := Matrix.of fun i j => c (plus (P.col i) (P.col j))
  let M := minor P.row P.col
  have hm : ((2:ℝ)^d) • (Mᵀ * M) = ((2:ℝ)^n) • C.map (Int.cast : ℤ → ℝ) := by
    ext i j
    rw [Matrix.smul_apply,smul_eq_mul,gram]
    exact congrFun (spectrum hc) (plus (P.col i) (P.col j))
  have hv : M.det^2 = ((2:ℝ)^P.exp)^2 := by rw [← P.volume,sq_abs]
  refine ⟨C.det,?_⟩
  have hu := congrArg Matrix.det hm
  rw [det_smul,det_smul,det_mul,det_transpose,← sq,hv,← Int.cast_det] at hu
  rw [pow_add,pow_mul,Nat.mul_comm 2 P.exp,pow_mul,pow_mul]
  exact hu

theorem price_bound (P : Piece h A) (hh : Gran h d) :
    n*Fintype.card A ≤ d*Fintype.card A + 2*P.exp := by
  obtain ⟨z,hz⟩ := det_integral P hh
  have h₀ : 0 < (z:ℝ) := pos_of_mul_pos_right (by rw [← hz]; positivity) (by positivity)
  have h₁ : (1:ℝ) ≤ z := by
    have hu : (0:ℤ) < z := by exact_mod_cast h₀
    exact_mod_cast (show (1:ℤ) ≤ z by omega)
  apply (pow_le_pow_iff_right₀ (by norm_num : (1:ℝ)<2)).mp
  rw [hz]
  exact le_mul_of_one_le_right (by positivity) h₁

theorem bias_bound (hh : Gran h d) : bias h ≤ (d:ℝ)*weight h := by
  obtain ⟨I,fi,di,⟨P⟩⟩ := selected h
  have he : (n:ℝ)*Fintype.card I ≤ (d:ℝ)*Fintype.card I + 2*P.exp := by
    exact_mod_cast price_bound P hh
  rw [P.size]
  linarith only [P.price,he]

theorem bias_rank (h : Bits n → Bool) :
    bias h ≤ (Nat.log 2 (bitMatrix (xorTable h)).rank:ℝ)*weight h := by
  obtain ⟨d,hd,he⟩ := depth h
  exact (bias_bound hd).trans (mul_le_mul_of_nonneg_right (by exact_mod_cast he)
    (by unfold weight total values; exact sum_nonneg fun i _ => by split <;> norm_num))

end LogRank.Walsh
