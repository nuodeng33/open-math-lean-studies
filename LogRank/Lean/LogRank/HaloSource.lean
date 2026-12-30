module

public import LogRank.HaloFusion

/-! The starting kernel is formed out of actual columns of the sign matrix. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Halo

open Finset Real
open scoped Classical
open Matrix LogRankConjecture
variable {X Y I J : Type} {n d r : ℕ} {f : X → Y → Bool}
variable {E O G H : Matrix X X ℝ}
variable {a b s t : ℝ}

theorem gram [Fintype I] (V : Matrix X I ℝ) : (V * Vᵀ).PosSemidef := by
  rw [← conjTranspose_eq_transpose_of_trivial]
  exact posSemidef_self_mul_conjTranspose V

theorem gram_entry [Fintype I] (V : Matrix X I ℝ) (i j : X) :
    (V * Vᵀ) i j = V i ⬝ᵥ V j := rfl

theorem start [Fintype I] (V : Matrix X I ℝ) (w : Y → I → ℝ)
    (hu : ∀ y, w y ⬝ᵥ w y ≤ 1) (he : ∀ i y, V i ⬝ᵥ w y = Paths.signed f i y) :
    Joint f (V * Vᵀ) (full X) := by
  refine ⟨gram V, (joint_zero f).left, ?_⟩
  intro y
  let R : Matrix X I ℝ := Matrix.of fun i => V i - Paths.signed f i y • w y
  let v := fun i => Paths.signed f i y
  have hp : (vecMulVec v v).PosSemidef := by
    simpa using posSemidef_vecMulVec_self_star v
  have h : V * Vᵀ - signChange f y (full X) =
      R * Rᵀ + (1 - w y ⬝ᵥ w y) • vecMulVec v v := by
    ext i j
    have hy : w y ⬝ᵥ V j = Paths.signed f j y := by rw [dotProduct_comm, he]
    have hr (x : X) : R x = V x - Paths.signed f x y • w y := rfl
    simp only [hr, v, Matrix.sub_apply, gram_entry, signChange, full, Matrix.of_apply,
      Matrix.add_apply, Matrix.smul_apply, vecMulVec_apply, sub_dotProduct, dotProduct_sub,
      smul_dotProduct, dotProduct_smul, smul_eq_mul, he, hy]
    ring
  rw [h]
  exact (gram R).add (hp.smul (sub_nonneg.mpr (hu y)))

def columns (f : X → Y → Bool) : Submodule ℝ (X → ℝ) :=
  Submodule.span ℝ (Set.range fun y : Y => fun i => Paths.signed f i y)

theorem col_rank [Fintype X] [Fintype Y] (h : ∀ j, E.col j ∈ columns f)
    (hr : (commMatrix f).rank ≤ r) : E.rank ≤ r+1 := by
  refine le_trans ?_ ((Paths.signed_rank f).trans (Nat.succ_le_succ hr))
  rw [← finrank_span_range_col, ← finrank_span_range_col]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨i,rfl⟩
  exact h i

end LogRank.Halo
