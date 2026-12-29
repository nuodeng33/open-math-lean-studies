module

public import LogRank.PhaseGramSeparable
public import LogRank.PhaseGramFinite
public import LogRank.PhaseGramPPT

/-! Signed Gaussian phases and their exact product decompositions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PhaseGram

open Matrix Real

variable {X Y I : Type} [Fintype I]

def signedWave (f : X → Y → Bool) (m n θ : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) : CellMatrix X Y :=
  Matrix.of fun u v => (kernel m n a b u v : ℂ) *
    Complex.exp (↑(θ * (Paths.signed f u.1 u.2 - Paths.signed f v.1 v.2)) * Complex.I)

theorem signedWave_eq {Γ : ℝ} (f : X → Y → Bool) (m n θ : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ) :
    signedWave f m n θ a b = transposeSecond (phase m n (θ*Γ) a b) := by
  rw [transposeSecond_phase]
  ext u v
  simp only [signedWave, Matrix.of_apply, hs]
  have he : θ * Γ * (Paths.signed f u.1 u.2 / Γ - Paths.signed f v.1 v.2 / Γ) =
      θ * (Paths.signed f u.1 u.2 - Paths.signed f v.1 v.2) := by
    field_simp
  rw [he]

theorem transposeSecond_direct (f : X → Y → Bool) (m n : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    transposeSecond ((direct f m n a b).map Complex.ofReal) =
      (crossed f m n a b).map Complex.ofReal := by
  rw [← partialTranspose_direct]
  rfl

theorem transposeSecond_crossed (f : X → Y → Bool) (m n : ℝ)
    (a : X → I → ℝ) (b : Y → I → ℝ) :
    transposeSecond ((crossed f m n a b).map Complex.ofReal) =
      (direct f m n a b).map Complex.ofReal := by
  rw [← transposeSecond_direct]
  rfl

variable [Fintype X] [Fintype Y]

theorem signedWave_sep {Γ m n θ : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : (θ*Γ)^2 ≤ m*n) :
    Separable (signedWave f m n θ a b) := by
  rw [signedWave_eq f m n θ a b hΓ hs]
  exact (phase_sep_of_le hm hn hc a b).transposeSecond

theorem signed_sep_of_le {Γ m n : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : scale Γ ^ 2 ≤ m*n) :
    Separable ((direct f m n a b).map Complex.ofReal) ∧
    Separable ((crossed f m n a b).map Complex.ofReal) := by
  have h : Separable ((crossed f m n a b).map Complex.ofReal) := by
    rw [crossed_eq_phase f m n a b hΓ hs]
    exact phase_sep_of_le hm hn hc a b
  exact ⟨by rw [← transposeSecond_crossed]; exact h.transposeSecond, h⟩

theorem signed_sep {Γ : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ) :
    Separable ((direct f (scale Γ) (scale Γ) a b).map Complex.ofReal) ∧
    Separable ((crossed f (scale Γ) (scale Γ) a b).map Complex.ofReal) := by
  have hm : 0 ≤ scale Γ := by unfold scale; positivity
  exact signed_sep_of_le f a b hΓ hs hm hm (sq _).le

theorem signed_finite {Γ m n : ℝ} (f : X → Y → Bool)
    (a : X → I → ℝ) (b : Y → I → ℝ) (hΓ : 0 < Γ)
    (hs : ∀ i y, a i ⬝ᵥ b y = Paths.signed f i y / Γ)
    (hm : 0 ≤ m) (hn : 0 ≤ n) (hc : scale Γ ^ 2 ≤ m*n) :
    ∃ (J : Type) (_ : Fintype J) (w : J → ℝ) (u : J → X → ℂ) (v : J → Y → ℂ),
      Fintype.card J ≤ Module.finrank ℝ (CellMatrix X Y) + 1 ∧
      (∀ i, 0 ≤ w i) ∧ (∀ i, ‖u i‖ ≤ 1) ∧ (∀ i, ‖v i‖ ≤ 1) ∧
      (direct f m n a b).map Complex.ofReal = ∑ i, w i • atom (u i) (v i) ∧
      (crossed f m n a b).map Complex.ofReal = ∑ i, w i • atom (u i) (star (v i)) := by
  have h := (signed_sep_of_le f a b hΓ hs hm hn hc).1.finite_bound
  rw [transposeSecond_direct] at h
  exact h

end LogRank.PhaseGram
