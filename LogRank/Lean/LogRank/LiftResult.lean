module

public import LogRank.LiftGrade

/-! A linear lower bound on the necessary order for universal graded recovery. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.NilTest

open Finset
open scoped Classical
variable {Z : Type} {d k s j : ℕ}


open Jet Matrix Square Compression

/-- Keeping only the first s orders can fail for every k at least 6s. This
occurs on a two-valued signal with exact quadratic vanishing at every node.
A test at some higher order detects this same instance. -/
theorem linear_obstruction (hs : 1 ≤ s) (hk : 6*s ≤ k) (hd : 2*k ≤ d) (B : ℝ) :
    let I := Fin (2^(s-1))
    let b := Fintype.card I + Fintype.card I
    let A := Key I b
    ∃ (τ L R a ε : ℝ) (p : Key A d → ℝ), 0 < τ ∧
      let z := lifted I b R⁻¹ τ
      let u := damp A d L *ᵥ p
      let q := quad (-a) u
      Miss s k (max B (fee k d)) a L R ε z ∅ p ∧
      (∀ x : Finset I, Jet.eval (z x - z ∅) ⬝ᵥ u =
          (a/2) * (Paths.signed whole x () - Paths.signed whole (∅ : Finset I) ())) ∧
      (∀ x : Finset I, Jet.eval (z x - z ∅) ⬝ᵥ q = 0) ∧
      ∃ t, s < t ∧ t ≤ s+s ∧ ∃ H : Op A d, Moment.Contractive H ∧
        (∀ i, H.col i ∈ positive z ∅) ∧
        ε^2*(1+Angle.mass H) < en (Square.read H q t) := by
  let I := Fin (2^(s-1))
  let b := Fintype.card I + Fintype.card I
  let : Nonempty I := ⟨⟨0,Nat.two_pow_pos _⟩⟩
  have hi : Fintype.card I = 2^(s-1) := Fintype.card_fin _
  obtain ⟨P⟩ := packed_exists hs (by omega : s+s ≤ d) hi (b := b) le_rfl
  have hf : 0 < fee k d := by unfold fee; positivity

  obtain ⟨τ,L,R,a,ε,p,ht,h,hval⟩ := linear_failure P hk (hf.trans_le (le_max_right B _))
  refine ⟨τ,L,R,a,ε,p,ht,h,?_,?_,h.band (by omega) hd (le_max_right _ _)⟩
  · intro x
    have he : (∅ : Finset I) ≠ univ := univ_nonempty.ne_empty.symm
    rw [hval]
    by_cases hx : x = univ
    · simp [Paths.signed,whole,hx,he]
      ring
    simp [Paths.signed,whole,hx,he]
  intro x
  apply h.vanish (by omega)
  rw [hval]
  split <;> simp

end LogRank.NilTest
