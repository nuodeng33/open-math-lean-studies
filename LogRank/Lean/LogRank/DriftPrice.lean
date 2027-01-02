module

public import LogRank.DriftFrame

/-! Bound the loss of a mixed test without a rank assumption on the residual. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Drift

open Finset Real
open scoped Classical
open Matrix Jet Compression Moment Square Grade Rounds
variable {X Y Z V I L H : Type} [Fintype Z] [Fintype V] [Fintype I] [Fintype L] [Fintype H]
    {d G j k r b B c : ℕ} {γ β D τ ξ S : ℝ}
    {w : Z → ℕ} {u : V → ℕ} {z : X → Z → ℝ} {z' : X → V → ℝ}

def price (τ ξ : ℝ) (C : Matrix H L ℝ) (R : Matrix I L ℝ) : ℝ :=
  ξ^2 * Angle.mass C + τ^2 * Angle.mass R

theorem price_nn (C : Matrix H L ℝ) (R : Matrix I L ℝ) : 0 ≤ price τ ξ C R :=
  add_nonneg (mul_nonneg (sq_nonneg _) (Angle.mass_nn _))
    (mul_nonneg (sq_nonneg _) (Angle.mass_nn _))

def aim (D γ β : ℝ) (j : ℕ) (R : Matrix (Key Z d) H ℝ) :=
  damp Z d (D/γ) * (damp Z d (β^j) * R)

theorem aim_mass (R : Matrix (Key Z d) H ℝ)
    (hγ : 1 ≤ γ) (hD : γ ≤ D) (hβ : 1 ≤ β) :
    Angle.mass (aim D γ β j R) ≤ Angle.mass R := by
  have hl : 1 ≤ D/γ := (one_le_div (zero_lt_one.trans_le hγ)).mpr hD
  exact (adv_mass_left (damp_contractive Z d hl) _).trans
    (adv_mass_left (damp_contractive Z d (one_le_pow₀ hβ)) R)

theorem pull_price {R : Matrix (Key Z d) H ℝ}
    {P : Matrix (Key Z d) I ℝ}
    {u₀ : W Z d → ℕ} {z₀ : X → W Z d → ℝ}
    {φ : Morph u₀ G z₀ u z' d}
    {U : Matrix (Key V d) (Key (W Z d) d) ℝ}
    (hγ : 1 ≤ γ) (hD : γ ≤ D)
    (h : Frame φ U β j) (hp : opLE P τ) (hf : opLE ((aim D γ β j R)ᵀ * P) ξ)
    (A : Matrix (Key V d) L ℝ) (C : Matrix H L ℝ) :
    Angle.mass ((damp Z d (D/γ) * ((J Z d)ᵀ * (φ.opᵀ * A)))ᵀ * P) ≤
      2 * price τ ξ C (A - U*(J Z d*R)*C) := by
  apply (factor_loss hp hf _ C).trans
  refine mul_le_mul_of_nonneg_left (add_le_add le_rfl
    (mul_le_mul_of_nonneg_left ?_ (sq_nonneg _))) (by norm_num)
  have hφ : Contractive φ.op := φ.energy
  have hl : 1 ≤ D/γ := (one_le_div (zero_lt_one.trans_le hγ)).mpr hD
  let E := A - U*(J Z d*R)*C
  apply le_trans _ ((adv_mass_left (damp_contractive Z d hl) _).trans
    ((adv_mass_left (J_contractive Z d).trans _).trans (adv_mass_left hφ.trans E)))
  have hj (M : Matrix (Key Z d) H ℝ) : (J Z d)ᵀ * (J Z d*M) = M := by
    ext i k
    exact congrFun (J_left (M.col k)) i
  have ht : (J Z d)ᵀ * (φ.opᵀ * (U * (J Z d * R))) = damp Z d (β^j) * R := by
    rw [← Matrix.mul_assoc φ.opᵀ,h.pull,← Matrix.mul_assoc _ (J Z d),
      damp_J,Matrix.mul_assoc,hj]
  unfold E aim
  rw [Matrix.mul_sub,Matrix.mul_sub,Matrix.mul_sub,← Matrix.mul_assoc φ.opᵀ,
    ← Matrix.mul_assoc (J Z d)ᵀ _ C,ht,← Matrix.mul_assoc _ _ C]

end LogRank.Drift
