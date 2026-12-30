module

public import LogRank.LayersCompact

/-! Multiplication by a column preserves the inner product under any choice of row weights. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Layers

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture
open LogRank.Halo
variable {X Y I J : Type} {n d r k : ℕ} {f : X → Y → Bool}
variable {U V : Submodule ℝ (X → ℝ)}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

def covers (f : X → Y → Bool) (V U : Submodule ℝ (X → ℝ)) : Prop :=
  ∀ (v : X → ℝ), v ∈ U → ∀ y, v * (Paths.signed f).col y ∈ V

def scale (w : X → ℝ) (E : Matrix X X ℝ) :=
  vecMulVec w w ⊙ E

theorem scale_pos (h : E.PosSemidef) (w : X → ℝ) : (scale w E).PosSemidef := by
  have hp : (vecMulVec w w).PosSemidef := by simpa using posSemidef_vecMulVec_self_star w
  exact hp.hadamard h

theorem scale_joint (h : Halo.Joint f E O) (w : X → ℝ) :
    Halo.Joint f (scale w E) (scale w O) := by
  refine ⟨scale_pos h.left w, scale_pos h.right w, fun y => ?_⟩
  have he : scale w E - signChange f y (scale w O) = scale w (E - signChange f y O) := by
    ext i j
    simp only [scale, Matrix.sub_apply, signChange, Matrix.of_apply, hadamard_apply,
      vecMulVec_apply]
    ring
  rw [he]
  exact scale_pos (h.remainder y) w

variable [Fintype X]

theorem proj_sub (hp : Eᵀ = E) (hq : Oᵀ = O) (he : E * E = E)
    (ho : O * O = O) (hc : E * O = O) : (E - O).PosSemidef := by
  have hr : O * E = O := by
    simpa only [transpose_mul,hq,hp] using congrArg Matrix.transpose hc
  have h : (E - O) * (E - O)ᵀ = E - O := by
    rw [transpose_sub, hp, hq, Matrix.sub_mul, Matrix.mul_sub, Matrix.mul_sub,
      he, ho, hc, hr, sub_self, sub_zero]
  exact h ▸ gram (E - O)

theorem projection (h : covers f V U) (P : Angle.Frame V) (Q : Angle.Frame U) :
    Halo.Joint f P.op Q.op := by
  refine ⟨gram P.B, gram Q.B, fun y => ?_⟩
  let A := signChange f y Q.op
  have ht : Aᵀ = A := by
    ext i j
    rw [transpose_apply]
    change Paths.signed f j y * Paths.signed f i y * Q.op j i =
      Paths.signed f i y * Paths.signed f j y * Q.op i j
    rw [mul_comm (Paths.signed f j y), ← transpose_apply Q.op i j, Q.trans]
  have hi : A * A = A := by
    ext i j
    have he : (Q.op * Q.op) i j = Q.op i j := congrArg (fun R => R i j) Q.idem
    rw [Matrix.mul_apply] at he
    simp only [A,Matrix.mul_apply,signChange,Matrix.of_apply]
    rw [← he,Finset.mul_sum]
    apply sum_congr rfl
    intro k _
    linear_combination (Paths.signed f i y * Paths.signed f j y * Q.op i k * Q.op k j) *
      Angle.sign_square f k y
  have hc : P.op * A = A := by
    ext i j
    have ha : A.col j = Paths.signed f j y • (Q.op.col j * (Paths.signed f).col y) := by
      ext k
      simp only [A, col_apply, signChange, Matrix.of_apply, Pi.smul_apply, smul_eq_mul,
        Pi.mul_apply]
      ring
    have hv : A.col j ∈ V := ha.symm ▸ V.smul_mem _ (h _ (Q.member j) y)
    exact congrFun (P.fix hv) i
  exact proj_sub P.trans ht P.idem hi hc

end LogRank.Layers
