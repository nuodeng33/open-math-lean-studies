module

public import LogRank.StatePickScalar

/-! Spectral coordinates for a possibly singular positive matrix. No positivity is required on its nullspace. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

variable {M N L : Matrix X X ℝ}

structure View (M : Matrix X X ℝ) where
  O : Matrix X X ℝ
  d : X → ℝ
  left : O * Oᵀ = 1
  right : Oᵀ * O = 1
  nn : ∀ i, 0 ≤ d i
  eq : M = rebuild O d

def see (h : M.PosSemidef) : View M :=
  let O := Classical.choose (decompose h)
  let a := Classical.choose_spec (decompose h)
  let g := Classical.choose_spec a
  ⟨O,Classical.choose a,g.1,g.2.1,g.2.2.1,g.2.2.2⟩

namespace View
variable (V : View M) (W : View N)

def rt := rebuild V.O (fun i => √(V.d i))

def val := ∑ i, V.d i * log (V.d i)

def price (e : ℝ) := rebuild V.O (fun i => slope e (V.d i))

theorem rt_symm : V.rtᵀ = V.rt := by
  simp only [rt,rebuild,transpose_mul,transpose_transpose,diagonal_transpose,Matrix.mul_assoc]

theorem rt_sq : V.rt * V.rt = M := by
  simp only [rt,build_prod V.right,Real.mul_self_sqrt (V.nn _)]
  exact V.eq.symm

theorem rt_mass : mass V.rt = M.trace := by rw [mass,V.rt_symm,V.rt_sq]

theorem sum_d : ∑ i, V.d i = M.trace := by
  conv => rhs; rw [V.eq,rebuild,Matrix.trace_mul_comm,← Matrix.mul_assoc,V.right,Matrix.one_mul]
  simp [Matrix.trace]

theorem atoms : Fintype.card {i // V.d i ≠ 0} ≤ M.rank := by
  rw [← Matrix.rank_diagonal]
  have hh : V.Oᵀ * M * V.O = diagonal V.d := by
    conv => lhs; arg 1; arg 2; rw [V.eq,rebuild]
    simp only [← Matrix.mul_assoc,V.right,Matrix.one_mul]
    rw [Matrix.mul_assoc,V.right,Matrix.mul_one]
  rw [← hh]
  exact (rank_mul_le_left _ _).trans (rank_mul_le_right _ _)

theorem nonpos (h : M.trace ≤ 1) : V.val ≤ 0 := by
  apply sum_nonpos
  intro i _
  have hu : V.d i ≤ 1 := (single_le_sum (s := univ) (f := V.d)
    (fun j _ => V.nn j) (mem_univ i)).trans (V.sum_d.le.trans h)
  exact mul_nonpos_of_nonneg_of_nonpos (V.nn _) (Real.log_nonpos (V.nn _) hu)

end View

end LogRank.StatePick
