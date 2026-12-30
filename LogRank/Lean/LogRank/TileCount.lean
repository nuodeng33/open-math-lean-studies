module

public import LogRank.TileCountAux

/-! Scale-sensitive counting for every Euclidean ball in a weakly stable lattice. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [FiniteDimensional ℝ E] {S : Finset X} {R : ℝ}

/-- There may be repeated labels in the affine selection step. Here the
labels themselves represent the distinct points to be counted. -/
theorem points (h : Weak (grid x S)) (hs : S.Nonempty)
    (hR : 0 < R) (hx : ∀ i ∈ S, ‖x i‖ ≤ R) (hf : Set.InjOn x (S : Set X))
    (hd : (dim (grid x S) : ℝ) ≤ 2^m * 2^37 * R^2) :
    log S.card ≤ 2^39 * (m+1:ℝ) * R^2 := by
  obtain ⟨j,hj⟩ := pow_unbounded_of_one_lt (2*R) (by norm_num : (1:ℝ)<2)
  exact count_aux (3*j+m) le_rfl h hs hR hx hf hj hd

/-- The estimate concerns any translate of a ball, and depends on
the rank of the differences in that ball. -/
theorem ball (h : Weak L) {z : E} {A : Finset E} (ha : A.Nonempty)
    (hR : 0 < R) (hx : ∀ y ∈ A, y ∈ L ∧ ‖y - z‖ ≤ R)
    (hd : (dim L:ℝ) ≤ 2^m * 2^37 * R^2) :
    log A.card ≤ 2^39 * (m+1:ℝ) * R^2 := by
  let u (y : E) := y - z
  have hu : grid u A ≤ L := by
    apply grid_le
    intro i hi j hj
    unfold u
    rw [sub_sub_sub_cancel_right]
    exact L.sub_mem (hx i hi).1 (hx j hj).1
  exact points (h.down hu) ha hR (fun i hi => (hx i hi).2)
    (fun _ _ _ _ he => sub_left_injective he) ((Nat.cast_le.mpr (dim_le hu)).trans hd)

end LogRank.Tile
