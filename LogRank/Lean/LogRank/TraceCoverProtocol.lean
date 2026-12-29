module

public import LogRank.TraceCoverSquare

/-! A communication bound that charges a different trace approximation on each tested cube, regardless of the ambient dimension. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

/-- The witnesses have exact zeros in the full embedding.
Only the spectrum of the repeated kernel on each test enters the dimension estimate. -/
def Fits (u : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (a : ℕ) (z : X → Fin a → ℝ),
    Captured ((5*u : ℕ) : ℝ) z (2^u) (40*u^2) ∧
    Fintype.card X * Fintype.card Y ≤ 2^u * population (Cheap u f z)

abbrev Side (u : ℕ) := Fin (2^screen u)

theorem Fits.square {F : Side u → Side u → Bool}
    (h : Fits u F) (hu : 32 ≤ u) (hr : height r ≤ u) (hm : 0 < m)
    (hb : m ≤ Grid.side (2*r) (screen u)) : Grid.HasSquare F m := by
  obtain ⟨a,z,hd,hp⟩ := h
  have hu' : 0 < u := by omega
  have he : Captured ((5*u : ℕ)*(1 : ℝ)) z (2^u) (40*u^2) := by
    rw [mul_one]; exact hd
  exact TraceCover.square (by norm_num : (0:ℝ) ≤ 1) he (rep_cost hu')
    (fun _ _ h => h.cert hu') (by positivity) hm hp
    ((Nat.mul_le_mul_left _ hb).trans (width_ok hu hr))
    (by rw [Fintype.card_fin]; exact screen_width hu)
    (by rw [Fintype.card_fin]; exact screen_price hu le_rfl)

omit [Fintype X] [Fintype Y] in
theorem ramsey (hu : 32 ≤ u) (hr : height r ≤ u) (hp : 0 < r)
    (h : ∀ l : Side u → X, ∀ w : Side u → Y, let g := fun i j => f (l i) (w j)
      Fits u g ∨ Fits u (Function.swap g)) :
    Grid.Ramsey f r (screen u) := by
  have hs := screen_pos (by omega : 0 < u)
  have hm : 0 < Grid.side (2*r) (screen u) := by unfold Grid.side; positivity
  intro l w
  rcases h l w with h|h
  · exact h.square hu hr hm le_rfl
  obtain ⟨b,v,z,he⟩ := h.square hu hr hm le_rfl
  exact ⟨b,z,v,fun i j => he j i⟩

theorem protocol (hu : 32 ≤ u) (hr : height (bitMatrix f).rank ≤ u)
    (h : ∀ l : Side u → X, ∀ w : Side u → Y, let g := fun i j => f (l i) (w j)
      Fits u g ∨ Fits u (Function.swap g)) :
    Computes f (2^21*u^7) := by
  by_cases hz : (bitMatrix f).rank = 0
  · apply (computes_rank_succ f).weaken
    rw [hz,Nat.zero_add]
    have : 0 < u := by omega
    exact Nat.one_le_iff_ne_zero.mpr (by positivity)
  exact ((ramsey hu hr (Nat.pos_of_ne_zero hz) h).protocol
    (screen_pos (by omega : 0 < u)) le_rfl).weaken (task_bits hu hr)

end LogRank.TraceCover
