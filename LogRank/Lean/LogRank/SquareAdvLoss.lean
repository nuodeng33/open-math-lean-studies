module

public import LogRank.SquareAdvBundle
public import LogRank.SquareAdvPrice

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X I L Z A : Type} [Fintype Z] [Fintype I] [Fintype L] [Fintype A]
    {d s : ℕ} {t : ℝ}

theorem bundle_mass (G : Matrix (Key Z d) L ℝ) (D : Matrix A (Key Z d × I) ℝ) :
    Angle.mass (bundle G D) = Angle.mass (Gᵀ * spun D) := by
  rw [Angle.mass_sum,Angle.mass_sum]
  simp only [Fintype.sum_prod_type,bundle,of_apply,Matrix.mul_apply,transpose_apply,spun_apply]
  rw [sum_comm]

theorem bundle_loss (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (D : Matrix A (Key Z d × I) ℝ) (hp : ∀ i, G.col i ∈ positive z x)
    (ho : Moment.opLE (F (d := d) z x * spun D) t) :
    Angle.mass (bundle G D) ≤ t^2 * Angle.mass G := by
  have hf : Gᵀ * F (d := d) z x = Gᵀ := by
    simpa only [transpose_mul,F_symm] using congrArg transpose (positive_fixed z x G hp)
  have hu : Cost (F (d := d) z x * spun D) (t^2) := ho
  have ht := hu.right_mul (sq_nonneg t) Gᵀ
  rwa [← Matrix.mul_assoc,hf,Angle.mass_trans,← bundle_mass] at ht

theorem measure_transition_price {Y : Type} [Fintype Y]
    (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (H : Matrix (Key Y d) L ℝ) (Q : Op Y d)
    (D : Matrix (Key Y d) (Key Z d × I) ℝ)
    (hG : Moment.Contractive G) (hc : Moment.Contractive H)
    (hp : ∀ i, G.col i ∈ positive z x) (s : ℕ)
    (ho : Moment.opLE (F (d := d) z x * spun (Q * D)) t) :
    measure H (bundle G D) s ≤
      2 * (measure H (D - Q * D) s + slotPrice d s * t^2 * Angle.mass G) := by
  have hh := (measure_price H (bundle G (Q * D)) hc s).trans
    (mul_le_mul_of_nonneg_left (bundle_loss z x G (Q * D) hp ho)
      (zero_le_one.trans (slotPrice_ge d s)))
  rw [← mul_assoc] at hh
  have he := measure_add H (bundle G (D-Q*D)) (bundle G (Q*D)) s
  rw [← bundle_add,sub_add_cancel] at he
  exact he.trans (mul_le_mul_of_nonneg_left
    (add_le_add (measure_bundle G _ H s hG) hh) (by norm_num))

theorem measure_transition {Y : Type} [Fintype Y]
    (z : X → Z → ℝ) (x : X) (G : Matrix (Key Z d) L ℝ)
    (H : Matrix (Key Y d) L ℝ) (Q : Op Y d)
    (D : Matrix (Key Y d) (Key Z d × I) ℝ)
    (hG : Moment.Contractive G) (hc : Moment.Contractive H)
    (hp : ∀ i, G.col i ∈ positive z x) (hs : s ≤ d)
    (ho : Moment.opLE (F (d := d) z x * spun (Q * D)) t) :
    measure H (bundle G D) s ≤
      2 * (measure H (D - Q * D) s + cutFee d * t^2 * Angle.mass G) := by
  exact (measure_transition_price z x G H Q D hG hc hp s ho).trans
    (mul_le_mul_of_nonneg_left (add_le_add le_rfl
      (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right
        (slotPrice_le hs) (sq_nonneg _)) (by
          rw [Angle.mass_sum]
          positivity))) (by norm_num))

end LogRank.Square
