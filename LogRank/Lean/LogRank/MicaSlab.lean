module

public import LogRank.MicaRankOne

/-! Represent a selected list of directions by a finite ordinary matrix with one block per sample. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Mica

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square
variable {I H J T X : Type} [Fintype I] [Fintype H] [Fintype J] [Fintype T]
    {A B C D P Q : Matrix I I ℝ} {U : Matrix I H ℝ} {V : Matrix I J ℝ}
    {v w : I → ℝ} {n m d k : ℕ} {a b c t R ε : ℝ}

def slab (U : X → Matrix I H ℝ) (z : Fin n → X) (a : ℝ) : Matrix I (Fin n × H) ℝ :=
  Matrix.of fun i p => a * U (z p.1) i p.2

omit [Fintype H] in
theorem slab_act (W : X → Matrix I H ℝ) (z : Fin n → X) (a : ℝ) (x : I → ℝ) (p : Fin n × H) :
    ((slab W z a)ᵀ *ᵥ x) p = a * ((W (z p.1))ᵀ *ᵥ x) p.2 := by
  simp only [slab,Matrix.mulVec,dotProduct,Matrix.transpose_apply,Matrix.of_apply,
    Finset.mul_sum,mul_assoc]

theorem slab_sq (W : X → Matrix I H ℝ) (z : Fin n → X) (a : ℝ) (x : I → ℝ) :
    en ((slab W z a)ᵀ *ᵥ x) = ∑ l, a^2 * en ((W (z l))ᵀ *ᵥ x) := by
  rw [en_sum,Fintype.sum_prod_type]
  simp only [slab_act,mul_pow,en_sum,mul_sum]

theorem slab_increment (W : X → Matrix I H ℝ) (z : Fin n → X) (a : ℝ)
    (u : X) (hn : ∀ x, (v ⬝ᵥ x)^2 ≤ en ((W u)ᵀ *ᵥ x)) (x : I → ℝ) :
    en ((slab W z a)ᵀ *ᵥ x) + a^2 * (v ⬝ᵥ x)^2 ≤ en ((slab W (Fin.cons u z) a)ᵀ *ᵥ x) := by
  rw [slab_sq,slab_sq,Fin.sum_univ_succ,add_comm]
  simp only [Fin.cons_zero,Fin.cons_succ]
  exact add_le_add (mul_le_mul_of_nonneg_left (hn _) (sq_nonneg _)) le_rfl

theorem slab_mass (W : X → Matrix I H ℝ) (z : Fin n → X) (a : ℝ) :
    Angle.mass (slab W z a) = ∑ l, a^2 * Angle.mass (W (z l)) := by
  rw [← Angle.mass_trans,Angle.mass_sum,Fintype.sum_prod_type]
  simp only [slab,Matrix.transpose_apply,Matrix.of_apply,mul_pow]
  refine sum_congr rfl fun l _ => ?_
  rw [← Angle.mass_trans (W _),Angle.mass_sum]
  simp only [Matrix.transpose_apply,Finset.mul_sum]

end LogRank.Mica
