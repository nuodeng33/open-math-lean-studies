module

public import LogRank.MicaWord

/-! A physical sample costs at most eight in trace regardless of the word degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N j : ℕ}
    {u g : Key Z h → ℝ} {P : Op Z h} {V : Matrix (Key Z h) I ℝ}
    {r a b R ρ ε δ α μ η ξ : ℝ} {τ : T → ℝ} {old F : T → Op Z h}

theorem kernel_entry (v : Key Z h → ℝ) (i j : Key Z h) :
    kernel (down Z h *ᵥ v) i j =
      if i = Jet.empty Z h then 0 else ((Sobolev.join Z h)ᵀ *ᵥ v) (i,j) := by
  rw [kernel,up,mul_diagonal,diagonal_mul,hankel,Matrix.of_apply]
  by_cases hi : i = Jet.empty Z h
  · simp [hi]
  rw [ite_eq_right hi,ite_eq_right hi,Sobolev.join,up,Sobolev.kron_diag,transpose_mul,
    diagonal_transpose,transpose_mul,down_symm,← mulVec_mulVec,mulVec_diagonal,
    ← mulVec_mulVec]
  ring

theorem kernel_trace (v : Key Z h → ℝ) : Angle.mass (kernel (down Z h *ᵥ v)) ≤ 8*en v := by
  apply le_trans _ (Sobolev.join_cost.transp (by norm_num) v)
  rw [Angle.mass_sum,en_sum,Fintype.sum_prod_type]
  refine sum_le_sum fun i _ => sum_le_sum fun j _ => ?_
  rw [kernel_entry]
  split
  · rw [zero_pow (by decide : 2 ≠ 0)]
    exact sq_nonneg _
  exact le_rfl

theorem atom_mass (w : Ray u N j) : Angle.mass (atom w) ≤ 8 :=
  (kernel_trace w.val).trans (mul_le_of_le_one_right (by norm_num) w.property.1)

theorem slab_empty (z : Fin n → Ray u N j) (a : ℝ) (i) :
    slab atom z a (Jet.empty Z h) i = 0 := by
  simp only [slab,Matrix.of_apply,atom,kernel_entry,ite_true,mul_zero]

theorem trace_cap (z : Fin n → Ray u N j) (hr : (n:ℝ)*a^2 ≤ R) :
    Angle.mass (slab atom z a) ≤ R*8 :=
  mass_cap atom_mass (by norm_num) hr z

end LogRank.Mica
