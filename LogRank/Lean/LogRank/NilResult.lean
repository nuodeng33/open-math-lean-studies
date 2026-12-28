module

public import LogRank.NilBoolean

/-! Small measurements on a Boolean column can conceal a later large one. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open Jet Matrix Square Compression

/-- For every fixed cutoff, one can pass every short test at every true
positive-moment probe and fail a longer test on the very same Boolean column.
No uniform change to the prefactor in the refitting price rescues the cutoff. -/
theorem late_boolean (j : ℕ) (h : 8*2^j < k) (hd : 2*k ≤ d) (B : ℝ) :
    let I := Fin (2^j)
    ∃ (τ L R a ε : ℝ) (p : Key I d → ℝ),
      Failure (j+1) k (max B (fee k d)) τ L R a ε p ∧
      let u := damp I d L *ᵥ p
      let q := concat u u + (-(a*τ^Fintype.card I)) • u
      (∀ x : Finset I, Jet.eval (nodes I τ x - nodes I τ ∅) ⬝ᵥ u =
          (a * τ^Fintype.card I / 2) *
            (Paths.signed whole x () - Paths.signed whole (∅ : Finset I) ())) ∧
      (∀ x : Finset I, Jet.eval (nodes I τ x - nodes I τ ∅) ⬝ᵥ q = 0) ∧
      ∃ t, j+1 < t ∧ t ≤ 2*k ∧ ∃ H : Op I d, Moment.Contractive H ∧
        (∀ i, H.col i ∈ positive (nodes I τ) ∅) ∧
        ε^2*(1+Angle.mass H) < en (Square.read H q t) := by
  let I := Fin (2^j)
  have hn : 0 < 2^j := Nat.two_pow_pos j
  let : Nonempty I := ⟨⟨0,hn⟩⟩
  have hI : Fintype.card I = 2^j := Fintype.card_fin _
  have hf : 0 < fee k d := by unfold fee; positivity
  obtain ⟨τ,L,R,a,ε,p,hp⟩ := failure_at hI h hd (hf.trans_le (le_max_right B _))
  have hp' : Failure (j+1) k (fee k d) τ L R a ε p := by
    refine { hp with expensive := fun g hg => ?_ }
    exact lt_of_le_of_lt (mul_le_mul_of_nonneg_right (le_max_right B _) hp.accuracy.le)
      (hp.expensive g hg)
  exact ⟨τ,L,R,a,ε,p,hp,hp.sign,hp.vanish (by omega),hp'.late (by omega) hd⟩

end LogRank.NilTest
