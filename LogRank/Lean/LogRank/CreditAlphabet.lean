module

public import LogRank.GaussianTruncate

/-! Counting distinct messages by the total error of separating cuts.
The confidence in any one sign may vary from row to row. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


def fair (X : Type) [Fintype X] (_ : X) := (Fintype.card X:ℝ)⁻¹

variable [Nonempty X] {n d : ℕ} {s c : I → X → ℝ}

theorem fair_law (X : Type) [Fintype X] [Nonempty X] : Paths.Mass (fair X) := by
  refine ⟨fun i => by unfold fair; positivity,?_⟩
  have h : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  simp only [fair,sum_const,card_univ,nsmul_eq_mul,mul_inv_cancel₀ h.ne']

theorem alphabet {L : Matrix X X ℝ} (h : Bridge (fair X) t z L)
    (ht : 0 ≤ t) (hd : 0 < d)
    (hy : 8*t * (∑ i, fair X i * (z i ⬝ᵥ z i)) ≤ d)
    (hh : 1/2 ≤ success L) :
    Fintype.card X ≤ 8 * (Fintype.card Z+1)^d := by
  have hb : 0 < (Fintype.card X:ℝ) := by exact_mod_cast Fintype.card_pos
  have hu := h.estimate (fair_law X) ht (inv_pos.mpr hb).le (fun _ => le_rfl) d hd hy
  have hh' : 1 ≤ (Fintype.card X:ℝ)⁻¹ * (8 * (Fintype.card Z+1:ℝ)^d) := by
    linarith only [hu,hh]
  rw [le_inv_mul_iff₀ hb,mul_one] at hh'
  exact_mod_cast hh'

def affordable (z : X → Z → ℝ) (t : ℝ) (d : ℕ) :=
  0 < d ∧ 8*t * (∑ x, fair X x * (z x ⬝ᵥ z x)) ≤ d

theorem count (ht : 0 ≤ t) (hd : affordable z (n*t) d)
    (hs : decides s) (ha : distinguishes s)
    (hc : ∀ i x, Separates (kernel t z) x (s i) (c i x))
    (he : unpaid (fair X) c n ≤ 1/2 ∨
      ∃ b : I → ℝ, (∀ i, (b i)^2 = 1) ∧ sideLoss (fair X) s c b n ≤ 1/2) :
    Fintype.card X ≤ 8 * (Fintype.card Z+1)^d := by
  have h₀ : 0 ≤ n*t := by positivity
  obtain ⟨L,hL⟩ := bridge h₀ z (fair X)
  apply alphabet hL h₀ hd.1 hd.2
  rcases he with he|⟨b,hb,he⟩
  · linarith only [hL.simultaneous (fair_law X) hs ha hc,he]
  linarith only [hL.oriented (fair_law X) hs ha hc hb,he]

end LogRank.Angle
