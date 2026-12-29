module

public import LogRank.TraceCoverWeighted
public import LogRank.TraceCoverProtocol

/-! Two sufficient tests on a cube. The coordinate names, origin, and affine approximation can depend on the cube. -/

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

/-- Recovery on a single list at the repetition count used by the protocol. -/
def Test (u : ℕ) (z : X → Z → ℝ) : Prop :=
  Near ((5*u : ℕ) : ℝ) z (2^u) (40*u^2) ∨
    ∃ (w : Z → ℕ) (h : Z → ℝ), Kraft w ∧
      2 * ∑ x, fair X x * energy w (z x-h) ≤ (u:ℝ)^2

theorem word_cap (u : ℕ) :
    (20*u^3)*2^(20*u^3) ≤ (2^u+1)^(40*u^2) := by
  apply (Nat.mul_le_mul_right _ (Nat.lt_two_pow_self (n := 20*u^3)).le).trans
  apply le_trans _ (Nat.pow_le_pow_left (Nat.le_succ _) _)
  rw [← pow_add,← pow_mul]
  apply Nat.pow_le_pow_right (by decide)
  exact (show 20*u^3+20*u^3 = u*(40*u^2) by ring).le

theorem Test.small [Nonempty X] (hu : 0 < u) (h : Test u z) :
    Small ((5*u : ℕ) : ℝ) z ((2^u+1)^(40*u^2)) := by
  rcases h with h|⟨w,y,hw,hy⟩
  · exact h.small (by positivity) (by positivity)
  have hp : 0 < 20*u^3 := by positivity
  have hb : 8*((5*u:ℕ):ℝ) * (∑ x, fair X x * energy w (z x-y)) ≤ ((20*u^3:ℕ):ℝ) := by
    push_cast
    linarith only [mul_le_mul_of_nonneg_left hy (by positivity : 0 ≤ 20*(u:ℝ))]
  have he := hw.small (z := fun x => z x-y) (by positivity : 0 ≤ ((5*u:ℕ):ℝ)) hp
    (word_cap u) hb
  simpa only [Small,center] using he

abbrev Cube (u : ℕ) := Fin (dimension (2^u) (40*u^2)) → Bool

def Local (u : ℕ) (f : X → Y → Bool) : Prop :=
  ∃ (a : ℕ) (z : X → Fin a → ℝ),
    (∀ l : Cube u → X, Test u (z ∘ l)) ∧
      Fintype.card X * Fintype.card Y ≤ 2^u * population (Cheap u f z)

theorem Local.fits (hu : 0 < u) (h : Local u f) : Fits u f := by
  obtain ⟨a,z,he,hp⟩ := h
  exact ⟨a,z,fun l => (he l).small hu,hp⟩

end LogRank.TraceCover
