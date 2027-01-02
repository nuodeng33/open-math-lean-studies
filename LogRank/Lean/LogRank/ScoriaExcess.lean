module

public import LogRank.ScoriaTerminal

/-! A large fit forces a definite defect at a common maximum, provided the late and observed energies are small. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scoria

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Square.Fast Square.Fast.Brook Square.Fast.Sobolev
open Iris Mica Set Kelvin
variable {Z I T : Type} [Fintype Z] [Fintype I] [Fintype T] {d h k K s n N N₀ j m l : ℕ}
    {u f : Coef Z h} {P : Op Z h} {A B : Matrix (Key Z h) I ℝ}
    {a b ρ ε δ t α μ η ξ κ₀ κ₁ X c e : ℝ} {times : T → ℝ}
    {old F : T → Op Z h} {z : Fin n → Ray u N₀ j} {φ : ℝ → ℝ}

variable {ν a₀ : ℝ}

def rawAmount (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (c t : ℝ) :=
  fourth h (labels u B κ₀ κ₁ N) c (signal u B κ₀ κ₁ α N f) t

def discrepancy (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (t : ℝ) :=
  let q := signal u B κ₀ κ₁ α N f
  let O := signal u B κ₀ κ₁ α N (concat f f)
  sqMean h (O t - q t * q t)

structure Excess (u : Coef Z h) (B : Matrix (Key Z h) I ℝ) (κ₀ κ₁ α : ℝ)
    (N : ℕ) (f : Coef Z h) (φ : ℝ → ℝ) (c t X : ℝ) : Prop where
  peak : Peak u B κ₀ κ₁ α N f φ c t
  high : X^4 < value u B κ₀ κ₁ α N f φ c t
  defect : rawAmount u B κ₀ κ₁ α N f c t / 6 < discrepancy u B κ₀ κ₁ α N f t

theorem deficit (hp : Peak u B κ₀ κ₁ α N f φ c t) (ht : t < bandTime (N+1))
    (hv : X^4 < value u B κ₀ κ₁ α N f φ c t)
    (ho : discount φ t * sqMean h (signal u B κ₀ κ₁ α N (concat f f) t) ≤ X^4/6) :
    Excess u B κ₀ κ₁ α N f φ c t X := by
  refine ⟨hp,hv,?_⟩
  rcases hp.control with h'|⟨_,h'⟩
  · exact (ht.ne h'.1).elim
  have he : sqMean h (signal u B κ₀ κ₁ α N (concat f f) t) <
      rawAmount u B κ₀ κ₁ α N f c t/6 := by
    apply lt_of_mul_lt_mul_left _ (exp_pos (-2*φ t)).le
    change discount φ t * _ < discount φ t * (_/6)
    rw [← mul_div_assoc]
    exact ho.trans_lt (div_lt_div_of_pos_right hv (by norm_num))
  unfold discrepancy rawAmount
  unfold rawAmount at he
  dsimp only
  linarith only [he,h']

theorem find (hr : Virga.Run K d ρ ε δ α f u P N₀ j e b κ₀ κ₁ times old F z a)
    (hs : Scale h m α c η) (hf : DegreeLE f k) (hk : k+k = h)
    (hz : f (Jet.empty Z h) = 0) (hg : en (dilate ((h:ℝ)*α) f) ≤ 1)
    (hx : central u) (h₀ : 0 < κ₀) (h₁ : 0 < κ₁)
    (hm : κ₀^2 * Angle.mass (kernel u) ≤ 1) (hn : κ₁^2 * (b^2*8) ≤ 1)
    (hφ : UpperSlope (bandTime (N+1)) φ) (hφ' : ContinuousOn φ (Icc 0 (bandTime (N+1))))
    (hp : φ 0 ≤ 0) {J : ℕ} (hu : 1 ≤ (16:ℝ)^l * κ₀) (hn' : J+l ≤ N)
    (hX : 0 ≤ X) (hv : charge h l J X < |f ⬝ᵥ u|) :
    ∃ t, Peak u (slab atom z a) κ₀ κ₁ α N f φ c t ∧
      X^4 < value u (slab atom z a) κ₀ κ₁ α N f φ c t ∧
      X^4 < exp (-2 * φ t + (8*η*(bandTime (N+1)-t) + (6*c*h+18*h))) := by
  have hB := (mul_le_mul_of_nonneg_left hr.select.chosen.trace (sq_nonneg _)).trans hn
  have hR := route hs hx hr.select.rotation h₀ h₁ hm hB N
  obtain ⟨t,ht⟩ := choose hs hf hk hR hφ hφ'
  have he := real_peak hr hs hφ hp ht.greatest hu hn' hX hv
  exact ⟨t,ht,he,he.trans_le (rail hs hf hk hz hg hR ht.range φ)⟩

end LogRank.Scoria
