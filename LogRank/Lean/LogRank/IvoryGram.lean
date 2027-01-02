module

public import LogRank.IvoryBase

/-! Each slot in a paired read contributes one copy of the Gram matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Ivory

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Fold

variable {Z I J : Type} [Fintype Z] [Fintype I] [Fintype J] {d : ℕ}

theorem read_dot_succ (H : Matrix (Key Z d) I ℝ) (f g : Coef Z d) (s : ℕ) :
    read H f (s+1) ⬝ᵥ read H g (s+1) =
      ∑ a, ∑ b, (H * Hᵀ) a b * (read H (slice f a) s ⬝ᵥ read H (slice g b) s) := by
  let X (y : Tape I s) (a : Key Z d) := read H (slice f a) s y
  let Y (y : Tape I s) (a : Key Z d) := read H (slice g a) s y
  have he (y : Tape I s) :
      (∑ i, read H f (s+1) (Match.cons i y) * read H g (s+1) (Match.cons i y)) =
      ∑ a, ∑ b, (H * Hᵀ) a b * (X y a * Y y b) := by
    simp only [read_step]
    change (Hᵀ *ᵥ X y) ⬝ᵥ (Hᵀ *ᵥ Y y) = _
    rw [← adjoint H,mulVec_mulVec]
    simp only [dotProduct,mulVec,mul_sum]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => mul_left_comm _ _ _
  rw [dotProduct,Match.sum_cons,sum_comm]
  simp only [he]
  rw [sum_comm]
  refine sum_congr rfl fun a _ => ?_
  rw [sum_comm]
  simp only [dotProduct,mul_sum]
  rfl

theorem read_dot {H : Matrix (Key Z d) I ℝ} {G : Matrix (Key Z d) J ℝ}
    (he : H * Hᵀ = G * Gᵀ) (f g : Coef Z d) (s : ℕ) :
    read H f s ⬝ᵥ read H g s = read G f s ⬝ᵥ read G g s := by
  induction s generalizing f g with
  | zero => simp only [dotProduct,Fintype.sum_unique,read_nil]
  | succ s ih =>
    rw [read_dot_succ,read_dot_succ,he]
    simp only [ih]

theorem read_en {H : Matrix (Key Z d) I ℝ} {G : Matrix (Key Z d) J ℝ}
    (he : H * Hᵀ = G * Gᵀ) (f : Coef Z d) (s : ℕ) :
    en (read H f s) = en (read G f s) :=
  read_dot he f f s

end LogRank.Ivory
