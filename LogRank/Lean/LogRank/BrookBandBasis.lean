module

public import LogRank.BrookSymm
public import LogRank.ArcBandFilter

/-! Choose the singular axes and put the slot and product in the same basis. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square.Fast.Brook

open Finset Matrix Jet Compression
open scoped Classical
variable {Z : Type} [Fintype Z] {d : ℕ} {v : Coef Z d}

open Sobolev
variable {U : Op Z d}

def Q (v : Coef Z d) : Op Z d := (Arc.Sharp.axis (kernel v)).O

def changeProduct (U : Op Z d) : Bi Z d :=
  Uᵀ * product Z d * kronecker U U

def letter (U : Op Z d) : Op Z d :=
  Arc.stem Z d * center Z d * U

theorem Q_left (v : Coef Z d) : Q v * (Q v)ᵀ = 1 := by
  ext i j
  have h := congrArg (fun A : Op Z d => A i j) (Arc.Sharp.axis (kernel v)).left
  by_cases he : i = j <;> simpa [Q,Matrix.one_apply,he] using h

theorem Q_right (v : Coef Z d) : (Q v)ᵀ * Q v = 1 := by
  ext i j
  have h := congrArg (fun A : Op Z d => A i j) (Arc.Sharp.axis (kernel v)).right
  by_cases he : i = j <;> simpa [Q,Matrix.one_apply,he] using h

theorem Q_short (v : Coef Z d) : Moment.Contractive (Q v) :=
  columns_shorten _ (Q_right v)

theorem changeProduct_cost (h : Uᵀ * U = 1) : Cost (changeProduct U) 16 := by
  have hu := columns_shorten _ h
  have hc := (cost_one hu).kron (cost_one hu) zero_le_one
  have hd := ((cost_one hu.trans).comp product_cost zero_le_one).comp hc (by norm_num)
  rw [changeProduct]
  simp only [one_mul,mul_one] at hd
  exact hd

theorem changeProduct_apply (U : Op Z d) (x y : Coef Z d) :
    changeProduct U *ᵥ Moment.tens x y =
      Uᵀ *ᵥ product Z d *ᵥ Moment.tens (U *ᵥ x) (U *ᵥ y) := by
  rw [changeProduct,← mulVec_mulVec,kron_tens,← mulVec_mulVec]

theorem changeProduct_comm (U : Op Z d) (x y : Coef Z d) :
    changeProduct U *ᵥ Moment.tens x y = changeProduct U *ᵥ Moment.tens y x := by
  rw [changeProduct_apply,changeProduct_apply,product_comm]

theorem changeProduct_assoc (h : U * Uᵀ = 1) (x y z : Coef Z d) :
    changeProduct U *ᵥ Moment.tens (changeProduct U *ᵥ Moment.tens x y) z =
    changeProduct U *ᵥ Moment.tens x (changeProduct U *ᵥ Moment.tens y z) := by
  have hu (x : Coef Z d) : U *ᵥ Uᵀ *ᵥ x = x := by
    rw [mulVec_mulVec,h,one_mulVec]
  simp only [changeProduct_apply,hu,product_assoc]

theorem letter_eq (U : Op Z d) :
    letter U = down Z d * center Z d * U := by
  have he : Arc.stem Z d * center Z d = down Z d * center Z d := by
    apply mulVec_injective
    funext x
    rw [Arc.stem,← mulVec_mulVec,← mulVec_mulVec,← mulVec_mulVec]
    funext a
    rw [mulVec_diagonal]
    by_cases h : a = empty Z d
    · rw [h,down_read,center_empty,mul_zero,mul_zero]
    simp [present,h]
  rw [letter,he]

theorem letter_zero (U : Op Z d) (a : Key Z d) :
    letter U (empty Z d) a = 0 := by
  rw [letter_eq,Matrix.mul_assoc,down,diagonal_mul]
  have he := center_empty (U.col a)
  exact mul_eq_zero_of_right _ he

theorem letter_short (h : Uᵀ * U = 1) : Moment.Contractive (letter U) := by
  rw [letter_eq]
  exact projected_short (projected_short down_short center_short) (columns_shorten _ h)

theorem letter_shared (h : U * Uᵀ = 1) :
    shared (letter U) =
      changeProduct U * kronecker (letter U)ᵀ (letter U)ᵀ := by
  have hu (x : Coef Z d) : U *ᵥ Uᵀ *ᵥ x = x := by
    rw [mulVec_mulVec,h,one_mulVec]
  have hd (x : Coef Z d) : up Z d *ᵥ down Z d *ᵥ x = x := by
    rw [mulVec_mulVec,left,one_mulVec]
  apply ext_tens
  intro x y
  rw [shared_pair,← mulVec_mulVec,kron_tens,changeProduct_apply,letter_eq]
  simp only [transpose_mul,down_symm,center_symm,← mulVec_mulVec,hu,
    product_left,product_right]
  rw [product,← mulVec_mulVec,link_pair,hd,hd]

end LogRank.Square.Fast.Brook
