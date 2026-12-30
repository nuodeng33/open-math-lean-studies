module

public import LogRank.TileMesh

/-! Counting integral functions even when the center is not itself integral. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [Fintype X] {V : Submodule ℝ (EuclideanSpace ℝ X)}
  {l R : ℝ} {z : EuclideanSpace ℝ X} {v : Y → EuclideanSpace ℝ X}

/-- Count integer-valued functions in a real subspace with the same
bound at every choice of center, using just the radius of the list. -/
theorem width_points (hl : 0 < l) (hw : width V l) {S : Finset Y}
    (hV : ∀ i, v i ∈ V) (hi : ∀ i, integral (v i)) (hf : Function.Injective v)
    (hR : 0 < R) (hn : ∀ i, ‖v i-z‖^2 ≤ l^2*R)
    (hd : (Module.finrank ℝ V:ℝ) ≤ 2^m * 2^37 * R) :
    log S.card ≤ 2^39 * (m+1:ℝ) * R := by
  rcases S.eq_empty_or_nonempty with rfl | hs
  · simp only [card_empty,Nat.cast_zero,log_zero]
    positivity
  let y := fun i => l⁻¹ • (v i-z)
  have hg : grid y S ≤ mesh V l := by
    apply grid_le
    intro i _ j _
    unfold y
    rw [← smul_sub,sub_sub_sub_cancel_right,smul_sub]
    exact (mesh V l).sub_mem (mesh_mem hl (hV i) (hi i)) (mesh_mem hl (hV j) (hi j))
  have hy (i : Y) (_ : i ∈ S) : ‖y i‖ ≤ sqrt R := by
    unfold y
    rw [norm_smul,Real.norm_of_nonneg (by positivity : 0 ≤ l⁻¹),inv_mul_le_iff₀ hl]
    apply le_of_sq_le_sq _ (by positivity)
    rw [mul_pow,Real.sq_sqrt hR.le]
    exact hn i
  have hj : (dim (grid y S):ℝ) ≤ 2^m * 2^37 * (sqrt R)^2 := by
    rw [Real.sq_sqrt hR.le]
    exact (Nat.cast_le.mpr ((dim_le hg).trans (mesh_dim _ _))).trans hd
  have h := points (Weak.down (mesh_weak hl hw) hg) hs (sqrt_pos_of_pos hR)
    hy (inject_scale (by positivity) (fun _ _ _ _ he => hf (sub_left_injective he))) hj
  rwa [Real.sq_sqrt hR.le] at h

end LogRank.Tile
