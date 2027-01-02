module

public import LogRank.IrisChart
public import LogRank.IrisEnergy

/-! Transfer between the finite quadratic packet and the moving two-copy observable. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Iris

open Finset Matrix Jet Compression Moment Square Square.Fast Brook
open scoped Classical
variable {I J : Type} [Fintype I] [Fintype J]
    {R : Type} [CommRing R] [Algebra ℝ R] {P : Ideal R}
    {d n : ℕ} {r α : ℝ} {L : R →ₗ[ℝ] ℝ} {x : I → R}
variable {M : Matrix J (J × J) ℝ} {w v : J → ℝ}

def cov [DecidableEq J] (B : Matrix I J ℝ) (w : J → ℝ) : Matrix I I ℝ :=
  (B*diagonal w) * (B*diagonal w)ᵀ

variable [DecidableEq J]

theorem raw_score (h : L 1 = 0) (x : I → R) (B : Matrix I J ℝ) (w : J → ℝ)
    (d : ℕ) (ε r : ℝ) :
    Mica.score d ε (packet r L x) (cov B w) =
      ε + sqMean d (raw d L r (cols x B) w 1) := by
  rw [cov,score_gram _ _ _ _ h,← cols_tint,raw,tone]

theorem raw_response (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (B : Matrix I J ℝ) (L : R →ₗ[ℝ] ℝ) (r : ℝ) (w : J → ℝ) (u : I → ℝ) :
    Mica.response d (packet r L x) (cov B w) u =
      r^2 * sqMean d (raw d L r (cols x B) w (lin x u)) := by
  rw [cov,response_gram hx hp,← cols_tint,raw,tone]

theorem old_le_moved (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1) (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (h : L 1 = 0) (B : Matrix I J ℝ) (ε : ℝ) :
    Mica.score d ε (packet r L x) (cov B w) ≤
      ε + 2^(15*d) * sqMean d (moved d L r (cols x B) M w v 1) := by
  rw [raw_score h]
  exact add_le_add le_rfl (raw_le_moved (cols_deep hx B) hp hm hw hv hr ha L 1)

theorem marked_le_raw (hx : Deep P 1 x) (hp : P^(d+1) = ⊥)
    (hm : Cost M 16) (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1)
    (hv : ∀ i, 1/2 ≤ v i ∧ v i ≤ 1) (hr : r^2 = d*α^2) (ha : 1 ≤ α)
    (L : R →ₗ[ℝ] ℝ) (B : Matrix I J ℝ) (u : I → ℝ) :
    r^2 * sqMean d (moved d L r (cols x B) M w v (lin x u)) ≤
      2^(15*d) * Mica.response d (packet r L x) (cov B w) u := by
  rw [raw_response hx hp,mul_left_comm]
  exact mul_le_mul_of_nonneg_left
    (moved_le_raw (cols_deep hx B) hp hm hw hv hr ha L (lin x u)) (sq_nonneg _)

end LogRank.Iris
