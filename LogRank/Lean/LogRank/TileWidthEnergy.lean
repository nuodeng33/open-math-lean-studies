module

public import LogRank.TileWidthBall

/-! A uniform charge for vanishing and for small affine dimension forces
a lower bound on the total squared norm of a weakly stable list. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Real Module
open scoped Classical

variable {X E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {L : Submodule ℤ E} {τ l : ℝ} {n : ℕ}

theorem width_scale_dim (z : X → E) (hl : l ≠ 0) (S : Finset X) :
    dim (grid z S) ≤ dim (grid (fun i => l • z i) S) := by
  rw [grid_dim,grid_dim]
  apply Submodule.finrank_mono
  apply Submodule.span_le.mpr
  rintro _ ⟨_,⟨i,hi,rfl⟩,_,⟨j,hj,rfl⟩,rfl⟩
  let D := Submodule.span ℝ (directions (fun i => l • z i) S)
  have h : l • (z i - z j) ∈ D := by
    rw [smul_sub]
    exact Submodule.subset_span ⟨l • z i,⟨i,hi,rfl⟩,l • z j,⟨j,hj,rfl⟩,rfl⟩
  have hh := D.smul_mem l⁻¹ h
  rwa [inv_smul_smul₀ hl] at hh

variable [Fintype X] [Nonempty X]

theorem width_energy (H : Capture) (v : X → E) (hw : Weak L) (hm : ∀ i, v i ∈ L)
    (hτ : 0 < τ) (hu : τ ≤ 1) (hn : 0 < n) (hd : finrank ℝ E ≤ n)
    (hz : ∀ S : Finset X, S.Nonempty → (∀ i ∈ S, v i = 0) →
      τ*n ≤ log (Fintype.card X:ℝ) - log (S.card:ℝ))
    (hf : ∀ S : Finset X, S.Nonempty →
      τ*((n:ℝ) - dim (grid v S) - 1) ≤ log (Fintype.card X:ℝ) - log (S.card:ℝ)) :
    (τ*n/2^54)*(Fintype.card X:ℝ) < ∑ i, ‖v i‖^2 := by
  by_contra! he
  rcases le_or_gt (τ*(n:ℝ)) 1 with h|h
  · obtain ⟨S,hs,h₀,hl⟩ := width_zeros v hw hm (by positivity) h he
    exact hl.not_ge (hz S hs h₀)
  obtain ⟨S,hs,h₁,h₂⟩ := width_capture H v hw hm hτ hu h hd he
  have hn₂ : 2 ≤ n := by
    by_contra! hh
    rw [show n = 1 by omega,Nat.cast_one,mul_one] at h
    exact h.not_ge hu
  have ht := mul_le_mul_of_nonneg_left (show (2:ℝ) ≤ n by exact_mod_cast hn₂) hτ.le
  linarith only [h,h₁,h₂,hf S hs,ht]

end LogRank.Tile
