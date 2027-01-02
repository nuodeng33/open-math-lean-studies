module

public import LogRank.SkylarkSuffix

/-! The extra component of the empty column costs at most one before halving and vanishes under projection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Skylark

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Sobolev Fold
variable {Z V I : Type} [Fintype Z] [Fintype V] [Fintype I] {d s k m j n N : ℕ}
    {P H A B C : Op Z d} {f u v x a : Coef Z d} {L η ξ b r : ℝ}


variable (e : Z ↪ V) (H : Op Z d) (a : Coef Z d) (w : Coef V d) (b : ℝ)

def output := (1/2:ℝ) • (inject d e * H) + (1/(2*b)) • vecMulVec (up V d *ᵥ w) a

theorem output_pull (hw : (inject d e)ᵀ *ᵥ w = 0) :
    (inject d e)ᵀ * output e H a w b = (1/2:ℝ) • H := by
  rw [output,Matrix.mul_add,Matrix.mul_smul,Matrix.mul_smul,
    ← Matrix.mul_assoc,unit_columns,Matrix.one_mul,mul_vecMulVec,forget_up e hw]
  simp

theorem output_short (hb : 0 < b) (hh : Contractive H) (ha : en a ≤ 1)
    (hw : en (up V d *ᵥ w) ≤ b^2) : Contractive (output e H a w b) := by
  intro x
  change en (_ *ᵥ x) ≤ en x
  rw [output,add_mulVec,smul_mulVec,smul_mulVec]
  exact blend_cost hb (en_nn x) (deep_comp (inject_short d e) hh x)
    (outer_cost ha hw x)

end LogRank.Skylark
