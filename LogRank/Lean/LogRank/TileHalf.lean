module

public import LogRank.TileHalfRows

/-! A list of independent lattice vectors with residues in a subgroup
can be replaced by a list of independent vectors of smaller or equal volume. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Matrix Finset
open scoped Classical
variable {n : ℕ} {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable {G : Type} [AddCommGroup G] {L : Submodule ℤ E}

theorem half_exact (π : L →+ G)
    (double : ∀ x : L, π x = 0 → ∃ y : L, x = y+y)
    (b : Fin n → L) (hi : LinearIndependent ℝ (fun i => (b i : E))) :
    ∃ c : Fin n → L, LinearIndependent ℝ (fun i => (c i : E)) ∧
      (2:ℝ)^n * mass (fun i => (c i : E)) =
        (2:ℝ)^(pivots (π ∘ b)).card * mass (fun i => (b i : E)) := by
  obtain ⟨c,A,hd,he⟩ := half_matrix π double b
  have h := mass_transform (fun i => (b i : E)) A
  rw [← funext he,mass_scale (fun i => (c i : E)),hd,abs_of_pos (by norm_num : (0:ℝ) < 2),
    abs_of_pos (by positivity : (0:ℝ) < 2^(pivots (π ∘ b)).card)] at h
  refine ⟨c,independent_of_mass_pos ?_,h⟩
  have hm := h.symm ▸ mul_pos (by positivity : (0:ℝ) < 2^(pivots (π ∘ b)).card) (mass_pos hi)
  exact pos_of_mul_pos_right hm (by positivity)

theorem half [Fintype G] (π : L →+ G)
    (double : ∀ x : L, π x = 0 → ∃ y : L, x = y+y)
    (hG : ∀ a : G, a+a = 0) (U : AddSubgroup G) (b : Fin n → L)
    (hb : ∀ i, π (b i) ∈ U) (hi : LinearIndependent ℝ (fun i => (b i : E))) :
    ∃ c : Fin n → L, LinearIndependent ℝ (fun i => (c i : E)) ∧
      (2:ℝ)^n * mass (fun i => (c i : E)) ≤
        Nat.card U * mass (fun i => (b i : E)) := by
  obtain ⟨c,hc,he⟩ := half_exact π double b hi
  have hp : (2:ℝ)^(pivots (π ∘ b)).card ≤ Nat.card U := by
    exact_mod_cast pivots_bound hG U (v := π ∘ b) hb
  exact ⟨c,hc,he.trans_le (mul_le_mul_of_nonneg_right hp (mass_nonneg _))⟩

end LogRank.Tile
