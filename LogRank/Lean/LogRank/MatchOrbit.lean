module

public import LogRank.MatchPeel

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Match

open Equiv Finset Matrix

variable {H L : Type} {g : ℕ} {v : H → ℝ} {w : L → ℝ} {E : Matrix H L ℝ}

theorem sym_residual_perm (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (J : Finset (Fin g)) (σ : Perm (Fin g)) :
    sym (residual v w E (J.map σ.toEmbedding)) = sym (residual v w E J) := by
  have h : residual v w E (J.map σ.toEmbedding) =
      fun z => residual v w E J (z.1 ∘ σ,z.2 ∘ σ) := by
    funext z
    unfold residual
    rw [← Equiv.prod_comp σ (fun i =>
      if i ∈ J.map σ.toEmbedding then E (z.1 i) (z.2 i) else v (z.1 i) * w (z.2 i))]
    simp
  rw [h, sym_input]

theorem absent_front {J : Finset (Fin (g+1))} (h : J.card < g+1) :
    ∃ σ : Perm (Fin (g+1)), 0 ∉ J.map σ.toEmbedding := by
  have hc : J.card < (univ : Finset (Fin (g+1))).card := by simpa using h
  obtain ⟨j, _, hj⟩ := exists_mem_notMem_of_card_lt_card hc
  refine ⟨Equiv.swap 0 j, fun hb => ?_⟩
  obtain ⟨a, ha, he⟩ := mem_map.mp hb
  change Equiv.swap 0 j a = 0 at he
  have hh := congrArg (Equiv.swap 0 j) he
  rw [Equiv.swap_apply_self, Equiv.swap_apply_left] at hh
  exact hj (hh ▸ ha)

theorem inv_choose_step {J : Finset (Fin (g+1))} (hj : J.card ≤ g) :
    ((g+1).choose J.card : ℝ)⁻¹ =
      fraction J * (g.choose J.card : ℝ)⁻¹ := by
  rw [fraction, card_compl, Fintype.card_fin]
  have hg : (g+1 : ℝ) ≠ 0 := by positivity
  have hc : (g.choose J.card : ℝ) ≠ 0 := by exact_mod_cast Nat.choose_ne_zero hj
  have hc' : ((g+1).choose J.card : ℝ) ≠ 0 := by
    exact_mod_cast Nat.choose_ne_zero (Nat.le.step hj)
  have hh := congrArg (fun n : ℕ => (n : ℝ)) (Nat.choose_mul_succ_eq g J.card)
  rw [Nat.cast_mul, Nat.cast_mul, Nat.cast_add, Nat.cast_one] at hh
  field_simp
  linarith

variable [Fintype H] [Fintype L]

theorem mass_sym_residual (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0) (J : Finset (Fin g)) :
    mass (sym (residual v w E J)) =
      (g.choose J.card : ℝ)⁻¹ ^ 2 * mass (sym (copies E J.card)) := by
  have hfull {n : ℕ} :
      mass (sym (residual v w E (univ : Finset (Fin n)))) =
        (n.choose (univ : Finset (Fin n)).card : ℝ)⁻¹ ^ 2 *
          mass (sym (copies E (univ : Finset (Fin n)).card)) := by
    have hF : residual v w E (univ : Finset (Fin n)) = copies E n := by
      funext z
      simp [residual, copies]
    rw [hF, card_univ, Fintype.card_fin]
    simp
  induction g with
  | zero =>
    have heq : J = univ := by ext i; exact Fin.elim0 i
    rw [heq]
    exact hfull
  | succ g ih =>
    have hj : J.card ≤ g+1 := by simpa using J.card_le_univ
    rcases hj.eq_or_lt with h | h
    · rw [J.eq_univ_of_card (by simpa using h)]
      exact hfull
    obtain ⟨σ,hσ⟩ := absent_front h
    rw [← sym_residual_perm v w E J σ, step_mass hv hw he hf hσ, ih,
      dropZero_card hσ, card_map, inv_choose_step (J := J) (Nat.le_of_lt_succ h)]
    simp only [fraction, card_compl, card_map]
    ring

/-- The two independent averages give a square of the binomial denominator. -/
theorem sym_residual_le (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (hf : E *ᵥ w = 0) (hE : Contract Eᵀ)
    {S : ℝ} (hS : mMass E ≤ S) (J : Finset (Fin g)) :
    mass (sym (residual v w E J)) ≤
      (g.choose J.card : ℝ)⁻¹ ^ 2 * (2^J.card * Real.exp S) := by
  rw [mass_sym_residual hv hw he hf]
  exact mul_le_mul_of_nonneg_left (sym_copies_mass_le hE hS _) (sq_nonneg _)

end LogRank.Match
