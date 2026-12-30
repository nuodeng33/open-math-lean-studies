module

public import LogRank.TileDifference

/-! Working with differences keeps the affine translations of subgroups free. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

def directions (x : X → E) (S : Finset X) : Set E :=
  Set.image2 (· - ·) (x '' (S : Set X)) (x '' (S : Set X))

def grid (x : X → E) (S : Finset X) : Submodule ℤ E :=
  Submodule.span ℤ (directions x S)

theorem grid_dim (x : X → E) (S : Finset X) :
    dim (grid x S) = Module.finrank ℝ (Submodule.span ℝ (directions x S)) := by
  rw [dim,grid,Submodule.span_span_of_tower]

variable {S T : Finset X}

omit [InnerProductSpace ℝ E]

theorem in_grid {i j : X} (hi : i ∈ S) (hj : j ∈ S) : x i - x j ∈ grid x S :=
  Submodule.subset_span ⟨x i,⟨i,hi,rfl⟩,x j,⟨j,hj,rfl⟩,rfl⟩

theorem grid_le (h : ∀ i ∈ S, ∀ j ∈ S, x i - x j ∈ L) : grid x S ≤ L := by
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  exact h i hi j hj

theorem grid_mono (x : X → E) (h : T ⊆ S) : grid x T ≤ grid x S :=
  grid_le (fun _ hi _ hj => in_grid (h hi) (h hj))

def shift (x : X → E) (S : Finset X) (o i : ↥S) : grid x S :=
  ⟨x i.val - x o.val, in_grid i.property o.property⟩

theorem grid_map [AddCommGroup G] (ht : T ⊆ S) (φ : grid x S →+ G)
    (U : AddSubgroup G) (a : G) (o : ↥S)
    (hv : ∀ i : ↥S, i.val ∈ T → φ (shift x S o i) - a ∈ U) :
    ∀ z : grid x S, (z:E) ∈ grid x T → φ z ∈ U := by
  intro z hz
  let P := (U.comap φ).toIntSubmodule.map (grid x S).subtype
  have hp : grid x T ≤ P := by
    apply grid_le
    intro i hi j hj
    let u : ↥S := ⟨i,ht hi⟩
    let v : ↥S := ⟨j,ht hj⟩
    refine ⟨shift x S o u - shift x S o v,?_,?_⟩
    · change φ (_ - _) ∈ U
      rw [map_sub,← sub_sub_sub_cancel_right _ _ a]
      exact U.sub_mem (hv u hi) (hv v hj)
    · change (x i - x o.val) - (x j - x o.val) = _
      exact sub_sub_sub_cancel_right _ _ _
  obtain ⟨c,hc,he⟩ := hp hz
  rw [← (show c = z from Subtype.ext he)]
  exact hc

end LogRank.Tile
