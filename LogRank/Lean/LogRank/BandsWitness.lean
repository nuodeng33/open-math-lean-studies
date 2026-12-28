module

public import LogRank.BandsCube

/-! A single cubic moment with differently scaled sites and a common letter. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Bands

open Finset Matrix Moment Compression Exchange
open scoped Classical
variable {A I J V O : Type} [Fintype A] [Fintype I] [Fintype J] [Fintype V] [Fintype O]
    {δ : ℝ}

open Jet Square


/-- Each position owns four distinct letters. The letter none is shared. -/
abbrev Letter (A : Type) := Option (A × Fin 4)
abbrev W (A : Type) := Key (Letter A) 3
abbrev small (a : A) : Letter A := some (a,0)
abbrev mark (a : A) : Letter A := some (a,1)
abbrev left (a : A) : Letter A := some (a,2)
abbrev right (a : A) : Letter A := some (a,3)

def scale (i : ℕ) : ℝ := (amp i)⁻¹ / 2

def witness (i : ℕ) (l : A → ℕ) : W A → ℝ :=
  ∑ a, (scale i • triple (left a) (right a) (mark a) +
    scale (i+l a) • triple (small a) none (mark a))

theorem witness_mem (i : ℕ) (l : A → ℕ) :
    witness i l ∈ positive cube ∅ := by
  apply (mem_positive _ _).2
  constructor
  · apply Submodule.sum_mem
    intro a _
    apply Submodule.add_mem
    · apply Submodule.smul_mem
      apply triple_space <;> simp [left,right,mark]
    apply Submodule.smul_mem
    apply triple_space <;> simp [small,mark]
  simp [witness,Finset.sum_apply,triple,cell,empty,three]

theorem scale_sq (i : ℕ) : scale i ^ 2 = reg i / 4 := by
  rw [scale,div_pow,inv_pow,reg]
  norm_num

theorem scale_pos (i : ℕ) : 0 < scale i :=
  div_pos (inv_pos.mpr (amp_pos i)) (by norm_num)

theorem scale_next (i l : ℕ) : scale (i+l) = scale i * (amp l)⁻¹ := by
  rw [scale,scale,amp,amp,amp,wt,wt,wt,pow_add,mul_pow,mul_inv]
  ring

theorem scale_le (i l : ℕ) : scale (i+l) ≤ scale i := by
  rw [scale_next]
  exact mul_le_of_le_one_right (scale_pos _).le (inv_le_one_of_one_le₀ (amp_ge _))

theorem fits (m : ℕ) : 6*(m:ℝ) ≤ amp m := by
  induction m with
  | zero => simpa using (amp_pos 0).le
  | succ m ih =>
    rw [amp_succ,Nat.cast_succ]
    linarith only [ih,amp_ge m]

end LogRank.Bands
