module

public import LogRank.BlockBounds

/-! Opposite colours of the very same table need different menu sizes.
The separation persists when the targets and the strategy images both move. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.BlockLift

open Finset
variable {n m : ℕ}


open StructureCompetition

variable {X : Type} [Fintype X] {f : X → X → Bool} {k : ℕ}

theorem Family.opposite_budgets (h : Family m f)
    (hl : 2^(131328*m) ≤ k) (hu : k < 2^(m*m)) :
    Covers f true k ∧ ¬ Covers f false k :=
  ⟨h.2.2.1.mono hl,fun hc => hu.not_ge (h.2.2.2.1 k hc)⟩

theorem Family.menu_gap (h : Family m f)
    (hl : 2^(131328*m) ≤ k) (hu : k < 2^(m*m)) :
    menuError f true k = 0 ∧ 1 ≤ menuError f false k ∧
      W_inf (rectStrategy f false) (cellTarget f false) = 0 := by
  obtain ⟨ht,hf⟩ := h.opposite_budgets hl hu
  have hk := (Nat.two_pow_pos _).trans_le hl
  exact ⟨(covers_iff_menu _ _ hk).mp ht,(no_cover_iff_gap _ _ hk).mp hf,
    rect_adaptive _ _⟩

theorem Family.robust_gap {I J : Type} [Finite I] [Nonempty I] [Finite J] [Nonempty J]
    {S : I → Set ℝ} {T : J → Set ℝ} {A B : Set ℝ} {δ ε : ℝ}
    (h : Family m f) (hl : 2^(131328*m) ≤ k) (hu : k < 2^(m*m))
    (hs : MenuObservation f false S A δ) (ht : MenuObservation f true T B ε) :
    1 - 2*δ - 2*ε ≤ W S A k - W T B k ∧
    1 - 4*δ ≤ W S A k - W_inf S A ∧ 1 - 4*δ ≤ Gamma S A := by
  obtain ⟨h₁,h₀⟩ := h.opposite_budgets hl hu
  have hk := (Nat.two_pow_pos _).trans_le hl
  obtain ⟨hg,hg'⟩ := hs.gap hk h₀
  exact ⟨sub_le_sub hg (ht.encode hk h₁),hg'⟩

theorem concurrent_gap (hm : 131328 < m) :
    ∃ f : Square (64*m) → Square (64*m) → Bool, Family m f ∧
      ∀ k : ℕ, 2^(131328*m) ≤ k → k < 2^(m*m) →
        menuError f true k = 0 ∧ 1 ≤ menuError f false k ∧
        W_inf (rectStrategy f false) (cellTarget f false) = 0 := by
  obtain ⟨f,hf⟩ := family_exists (m := m) (by omega)
  exact ⟨f,hf,fun _ => hf.menu_gap⟩

theorem first_budget (hm : 131328 < m) :
    ∃ f : Square (64*m) → Square (64*m) → Bool, Family m f ∧
      menuError f true (2^(131328*m)) = 0 ∧ 1 ≤ menuError f false (2^(131328*m)) := by
  obtain ⟨f,hf,hs⟩ := concurrent_gap hm
  obtain ⟨h₁,h₂,_⟩ := hs _ le_rfl (pow_lt_pow_right₀ (by decide)
    (Nat.mul_lt_mul_of_pos_right hm (by omega)))
  exact ⟨f,hf,h₁,h₂⟩

end LogRank.BlockLift
