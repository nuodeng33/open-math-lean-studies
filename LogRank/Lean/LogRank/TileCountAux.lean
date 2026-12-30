module

public import LogRank.TileHalving

/-! Counting a ball by combining parity classes with affine restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Tile

open Finset Real
open scoped Classical
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {n j k m : ℕ} {X Y G : Type} {L P : Submodule ℤ E} {x : X → E}

variable [FiniteDimensional ℝ E] {S : Finset X} {R : ℝ}

/-- The induction decreases either the radius or the dimension.
Dividing vectors by two requires two extra bits in the dimension bound. -/
theorem count_aux (N : ℕ) {j m : ℕ} (hn : 3*j + m ≤ N)
    (h : Weak (grid x S)) (hs : S.Nonempty)
    (hR : 0 < R) (hx : ∀ i ∈ S, ‖x i‖ ≤ R) (hf : Set.InjOn x (S : Set X))
    (hr : 2*R < 2^j)
    (hd : (dim (grid x S):ℝ) ≤ 2^m * 2^37 * R^2) :
    log S.card ≤ 2^39 * (m+1:ℝ) * R^2 := by
  induction N using Nat.strong_induction_on generalizing x S R j m with
  | ind N ih =>
    cases j with
    | zero =>
      rw [pow_zero] at hr
      rw [tiny h hs hx hf hr,Nat.cast_one,log_one]
      positivity
    | succ j =>
      by_cases h₀ : (2:ℝ)^37*R^2 < dim (grid x S)
      · obtain ⟨T,ht,hne,he,hb⟩ := large_step h hs hR hx h₀
        cases m with
        | zero => rw [pow_zero,one_mul] at hd; exact (h₀.not_ge hd).elim
        | succ m =>
          rw [pow_succ (2:ℝ) m] at hd
          have hd' : (dim (grid x T):ℝ) ≤ 2^m * 2^37 * R^2 := by
            linarith only [hb,hd]
          have hu := ih (3*(j+1)+m) (by omega) (le_refl (3*(j+1)+m)) (h.down (grid_mono x ht)) hne hR
            (fun i hi => hx i (ht hi)) (hf.mono ht) hr hd'
          push_cast
          linarith only [he,hu]
      · obtain ⟨T,ht,hne,he,hb⟩ := parity_grid h hs
        have h₁ := le_of_not_gt h₀
        let y : X → E := fun i => (1/2:ℝ) • x i
        have hy (i : X) (hi : i ∈ T) : ‖y i‖ ≤ R / 2 := by
          unfold y
          rw [norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/2)]
          linarith only [hx i (ht hi)]
        have hd' : (dim (grid y T):ℝ) ≤ 2^(m+2)*2^37*(R/2)^2 := by
          rw [pow_add]
          apply le_trans (Nat.cast_le.mpr (dim_le hb))
          linarith only [hd]
        rw [pow_succ] at hr
        have hr' : 2*(R/2) < 2^j := by linarith only [hr]
        have hf' : Set.InjOn y (T : Set X) :=
          inject_scale (by norm_num) (hf.mono ht)
        have hu := ih (3*j+(m+2)) (by omega) (le_refl (3*j+(m+2)))
          (h.down hb) hne (by positivity : 0 < R/2) hy hf' hr' hd'
        push_cast at hu
        linarith only [he,h₁,hu,show 0 ≤ (m:ℝ)*R^2 by positivity]

end LogRank.Tile
