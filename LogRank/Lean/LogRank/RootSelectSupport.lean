module

public import LogRank.RootSelectOverlap

/-! A positive part of a mixture cannot see a null direction of the whole. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.RootSelect

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open StatePick Real BinaryGrowth Angle RootPrice
variable {t c s ε δ l : ℝ}

variable [Fintype I] {M N : Matrix I I ℝ}
variable (V : StatePick.View M) (W : StatePick.View N)

def Supported := ∀ i j, roots V i = 0 → V.joint W i j * W.d j = 0

theorem row (i : I) : (V.Oᵀ*N*V.O) i i = ∑ j, V.joint W i j * W.d j := by
  have he : V.Oᵀ*N*V.O = rebuild (V.Oᵀ*W.O) W.d := by
    conv => lhs; lhs; rhs; rw [W.eq]
    simp only [rebuild,transpose_mul,transpose_transpose,Matrix.mul_assoc]
  rw [he,rebuild,Matrix.mul_apply]
  apply sum_congr rfl
  intro j _
  rw [mul_diagonal,transpose_apply,View.joint]
  ring

theorem own (i : I) : (V.Oᵀ*M*V.O) i i = V.d i := by
  have hd : V.Oᵀ * M * V.O = diagonal V.d := by
    conv => lhs; lhs; rhs; rw [V.eq,rebuild]
    simp only [← Matrix.mul_assoc,V.right,Matrix.one_mul]
    rw [Matrix.mul_assoc,V.right,Matrix.mul_one]
  rw [hd,diagonal_apply_eq]

include W in
theorem nonneg (i : I) : 0 ≤ (V.Oᵀ*N*V.O) i i := by
  rw [row V W]
  exact sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (W.nn j)

theorem supports {K : Matrix I I ℝ} (U : StatePick.View K)
    (ht : 0 < t) (hc : 0 ≤ c) (he : t • N + c • K = s • M) :
    Supported V W := by
  intro i j hi
  have hv : V.d i = 0 := by rw [← cube V i,hi]; norm_num
  have hu := congrArg (fun G : Matrix I I ℝ => (V.Oᵀ*G*V.O) i i) he
  simp only [Matrix.mul_add,Matrix.add_mul,Matrix.mul_smul,Matrix.smul_mul,
    Matrix.add_apply,Matrix.smul_apply,smul_eq_mul,own V,hv,mul_zero] at hu
  have hh : (V.Oᵀ*N*V.O) i i ≤ 0 := by
    apply nonpos_of_mul_nonpos_right _ ht
    linarith only [hu,mul_nonneg hc (nonneg V U i)]
  rw [row V W] at hh
  have hn (k : I) : 0 ≤ V.joint W i k * W.d k := mul_nonneg (sq_nonneg _) (W.nn k)
  exact le_antisymm ((single_le_sum (f := fun j => V.joint W i j * W.d j)
    (fun k _ => hn k) (mem_univ j)).trans hh) (hn j)

end LogRank.RootSelect
