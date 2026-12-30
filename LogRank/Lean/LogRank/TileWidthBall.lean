module

public import LogRank.TileWidthTrim

/-! A list of very small mean squared norm in a weakly stable subgroup
either vanishes on almost all inputs or gives a low-dimensional restriction. -/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Tile
open Finset Real Module
open scoped Classical

variable {X E : Type} [Fintype X] [Nonempty X] [NormedAddCommGroup E]
  [InnerProductSpace ℝ E] {L : Submodule ℤ E} {τ : ℝ} {n : ℕ}

theorem width_zeros (v : X → E) (hw : Weak L) (hm : ∀ i, v i ∈ L)
    (ht : 0 < τ*(n:ℝ)) (hu : τ*(n:ℝ) ≤ 1)
    (he : ∑ i, ‖v i‖^2 ≤ (τ*n/2^54)*(Fintype.card X:ℝ)) :
    ∃ S : Finset X, S.Nonempty ∧ (∀ i ∈ S, v i = 0) ∧
      log (Fintype.card X:ℝ) - log (S.card:ℝ) < τ*n := by
  have h : τ*(n:ℝ)/2^54 ≤ 1/2 * (τ*n/8) := by linarith only [ht]
  obtain ⟨S,hs,hz,hl⟩ := width_trim v (by norm_num : (0:ℝ) < 1/2)
    (div_nonneg ht.le (by norm_num : (0:ℝ) ≤ 8)) (by linarith only [hu])
    (he.trans (mul_le_mul_of_nonneg_right h (Nat.cast_nonneg _)))
  refine ⟨S,hs,?_,by linarith only [ht,hl]⟩
  intro i hi
  by_contra hn
  have ha := pow_le_pow_left₀ zero_le_one (hw.one_le_norm (hm i) hn) 2
  linarith only [ha,hz i hi]

variable [FiniteDimensional ℝ E]

theorem width_capture (H : Capture) (v : X → E) (hw : Weak L) (hm : ∀ i, v i ∈ L)
    (hτ : 0 < τ) (hu : τ ≤ 1) (ht : 1 < τ*(n:ℝ)) (hn : finrank ℝ E ≤ n)
    (he : ∑ i, ‖v i‖^2 ≤ (τ*n/2^54)*(Fintype.card X:ℝ)) :
    ∃ T : Finset X, T.Nonempty ∧
      log (Fintype.card X:ℝ) - log (T.card:ℝ) ≤ 1/32 + τ*n/16 ∧
      τ*(dim (grid v T):ℝ) ≤ τ*n/64 := by
  have hp : (0:ℝ) < τ*n/2^48 := div_pos (zero_lt_one.trans ht) (by norm_num)
  have hx : τ*(n:ℝ)/2^54 = τ*n/2^48 * (1/64) := by ring
  rw [hx] at he
  obtain ⟨B,hB,hv,hl⟩ := width_trim v hp (by norm_num : (0:ℝ) ≤ 1/64)
    (by norm_num) he
  have hb : Weak (grid v B) := hw.down (grid_le fun i _ j _ => L.sub_mem (hm i) (hm j))
  have hy (i : X) (hi : i ∈ B) : ‖v i‖ ≤ √(τ*n/2^48) := by
    apply le_of_sq_le_sq _ (sqrt_nonneg _)
    rw [sq_sqrt hp.le]
    exact hv i hi
  obtain ⟨T,_,hT,hd,hr⟩ := H hb hB (sqrt_pos.mpr hp) hy
    (div_pos hτ (by norm_num : (0:ℝ) < 64)) (by linarith only [hu])
  have hd₀ : dim (grid v B) ≤ n := (Submodule.finrank_le _).trans hn
  have hd₁ := mul_le_mul_of_nonneg_left
    (Nat.cast_le.mpr hd₀ : (dim (grid v B):ℝ) ≤ n) hτ.le
  rw [sq_sqrt hp.le] at hr
  exact ⟨T,hT,by linarith only [hl,hd,hd₁],by linarith only [hr]⟩

end LogRank.Tile
