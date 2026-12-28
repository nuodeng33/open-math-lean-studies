module

public import LogRank.SquareAdvLoss
public import LogRank.SquareAdvScalar

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X I L Z : Type} [Fintype Z] [Fintype I] [Fintype L]
    {d s : ℕ} {t : ℝ}

/-- Transfer one read to the residual in the expanded alphabet. The cost of the
projected part is charged to the squared Hilbert-Schmidt norm of the probe. -/
theorem advance (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) (H : Matrix (Key (W Z d) d) L ℝ)
    (hc : Moment.Contractive H) (hpos : ∀ i, H.col i ∈ positive (widen z R S) x)
    (hs : s+1 ≤ d)
    (hop : Moment.opLE (F (d := d) z x * spun (B z R S x * spread p)) t) :
    measure ((J Z d)ᵀ * H) p (s+1) ≤
      2 * (measure H (J Z d * spread p -
        E (d := d) (widen z R S) x * (J Z d * spread p)) s +
        cutFee d * t^2 * Angle.mass H) := by
  obtain ⟨hG,hm,hg⟩ := restrict_probe z R S x H hc hpos
  rw [B,Matrix.mul_assoc] at hop
  rw [measure_advance]
  exact (measure_transition z x _ H (E (d := d) (widen z R S) x) (J Z d * spread p)
    hG hc hg (by omega : s ≤ d) hop).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hm (mul_nonneg
        (zero_le_one.trans (cutFee_ge _)) (sq_nonneg _)))) (by norm_num))

omit [Fintype I] in
/-- The residual entering the next step still vanishes on the new points. -/
theorem advance_zero (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) :
    E (d := d) (widen z R S) x * (J Z d * spread p -
      E (d := d) (widen z R S) x * (J Z d * spread p)) = 0 := by
  rw [Matrix.mul_sub,← Matrix.mul_assoc (E _ _) (E _ _),E_idem,sub_self]

theorem advance_price (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) (H : Matrix (Key (W Z d) d) L ℝ)
    (hc : Moment.Contractive H) (hpos : ∀ i, H.col i ∈ positive (widen z R S) x)
    (s : ℕ)
    (hop : Moment.opLE (F (d := d) z x * spun (B z R S x * spread p)) t) :
    measure ((J Z d)ᵀ * H) p (s+1) ≤
      2 * (measure H (J Z d * spread p -
        E (d := d) (widen z R S) x * (J Z d * spread p)) s +
        slotPrice d s * t^2 * Angle.mass H) := by
  obtain ⟨hG,hm,hg⟩ := restrict_probe z R S x H hc hpos
  rw [B,Matrix.mul_assoc] at hop
  rw [measure_advance]
  exact (measure_transition_price z x _ H (E (d := d) (widen z R S) x) (J Z d * spread p)
    hG hc hg s hop).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_left hm (mul_nonneg
        (zero_le_one.trans (slotPrice_ge d s)) (sq_nonneg _)))) (by norm_num))


theorem advance_mass (z : X → Z → ℝ) (R : X → Op Z d) (S : ℝ) (x : X)
    (p : Matrix (Key Z d) I ℝ) :
    Angle.mass (J Z d * spread p - E (d := d) (widen z R S) x * (J Z d * spread p)) ≤
      4^d * Angle.mass p := by
  classical
  have hr : Moment.Contractive (1-E (d := d) (widen z R S) x) := by
    intro v
    rw [Moment.test,sub_mulVec,one_mulVec]
    exact proj_residual (E_symm _ _) (E_idem _ _) v
  have h₁ := (cost_one hr).frobenius (J Z d * spread p)
  have h₂ := (cost_one (J_contractive Z d)).frobenius (spread p)
  rw [Matrix.sub_mul,Matrix.one_mul,one_mul] at h₁
  rw [one_mul] at h₂
  exact h₁.trans (h₂.trans (spread_mass p))

end LogRank.Square
