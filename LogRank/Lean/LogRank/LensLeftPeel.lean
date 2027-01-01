module

public import LogRank.LensLeftShuffle

/-! One row average gives one inverse binomial coefficient. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Lens.Left

open Equiv Finset Matrix Match

variable {H L : Type} {g : ℕ} {v : H → ℝ} {w : L → ℝ} {E : Matrix H L ℝ}

variable [Fintype H] [Fintype L]

theorem rows_perm (v : H → ℝ) (w : L → ℝ) (E : Matrix H L ℝ)
    (J : Finset (Fin g)) (σ : Perm (Fin g)) :
    mass (rows (residual v w E (J.map σ.toEmbedding))) = mass (rows (residual v w E J)) := by
  have h : residual v w E (J.map σ.toEmbedding) =
      fun z => residual v w E J (z.1 ∘ σ,z.2 ∘ σ) := by
    funext z
    unfold Match.residual
    rw [← Equiv.prod_comp σ (fun i =>
      if i ∈ J.map σ.toEmbedding then E (z.1 i) (z.2 i) else v (z.1 i) * w (z.2 i))]
    simp
  rw [h, rows_mass_reindex]

theorem peel (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) {J : Finset (Fin (g+1))} (h0 : 0 ∉ J) :
    mass (rows (residual v w E J)) =
      fraction J * mass (rows (residual v w E (dropZero J))) := by
  rw [rows_mass,rows_mass,dotProduct,dotProduct,sum_words_cons,Fintype.sum_prod_type]
  simp only [mul_sum]
  refine sum_congr rfl fun x _ => sum_congr rfl fun y _ => ?_
  rw [sum_comm]
  have hs (b : L) :
      (∑ a, residual v w E J (cons a x,cons b y) *
        rows (residual v w E J) (cons a x,cons b y)) =
      w b * w b * (fraction J * (residual v w E (dropZero J) (x,y) *
        rows (residual v w E (dropZero J)) (x,y))) := by
    have hh := lower_residual v w hv he h0 x (cons b y)
    rw [Match.cons_zero, Match.tail_cons] at hh
    simp only [residual_front v w E h0, rows]
    trans w b * residual v w E (dropZero J) (x,y) *
        (∑ a, v a * shuffle (fun z => residual v w E J (z,cons b y)) (cons a x))
    · rw [mul_sum]
      exact sum_congr rfl fun a _ => by ring
    rw [hh]
    ring
  simp_rw [hs, ← sum_mul]
  change (w ⬝ᵥ w) * _ = _
  rw [hw,one_mul]

theorem rows_mass_residual (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (he : Eᵀ *ᵥ v = 0) (J : Finset (Fin g)) :
    mass (rows (residual v w E J)) =
      (g.choose J.card : ℝ)⁻¹ * mass (sym (copies E J.card)) := by
  have hfull {n : ℕ} :
      mass (rows (residual v w E (univ : Finset (Fin n)))) =
        (n.choose (univ : Finset (Fin n)).card : ℝ)⁻¹ *
          mass (sym (copies E (univ : Finset (Fin n)).card)) := by
    have hF : residual v w E (univ : Finset (Fin n)) = copies E n := by
      funext z
      simp [Match.residual, copies]
    rw [hF, card_univ, Fintype.card_fin, sym_copies]
    change mass (rowPower E n) = _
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
    rw [← rows_perm v w E J σ, Lens.Left.peel hv hw he hσ, ih,
      dropZero_card hσ, card_map, inv_choose_step (J := J) (Nat.le_of_lt_succ h)]
    simp only [fraction, card_compl, card_map]
    ring

end LogRank.Lens.Left
