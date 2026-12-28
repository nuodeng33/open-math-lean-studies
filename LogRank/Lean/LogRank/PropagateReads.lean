module

public import LogRank.RoomBounds

/-! A uniform propagation estimate over simultaneous probe columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Rounds

open Finset Matrix Real Filter
variable {I X Y Z L : Type} {b n k d t m c r j : ℕ}

open Jet Compression
open scoped Classical
variable {V V' : Type} [Fintype Z] [Fintype I] [Fintype V] [Fintype V']
    {z : X → Z → ℝ} {z' : X → V → ℝ} {z'' : X → V' → ℝ}
    {T U : X → Finset Y}


set_option exponentiation.threshold 10000

def stepConst (d : ℕ) : ℕ → ℝ
  | 0 => 0
  | t+1 => 2 * 4^d * (stepConst d t + Square.cutFee d)

theorem stepConst_nn (d t : ℕ) : 0 ≤ stepConst d t := by
  induction t with
  | zero => exact le_rfl
  | succ t ih =>
    rw [stepConst]
    have := zero_le_one.trans (Square.cutFee_ge d)
    positivity

def charge (d t b : ℕ) := stepConst d t / (↑(b^16):ℝ)^2

theorem charge_nn (d t b : ℕ) : 0 ≤ charge d t b :=
  div_nonneg (stepConst_nn _ _) (sq_nonneg _)

theorem charge_bound {s : ℕ} (hs : s ≤ d) :
    2 * 4^d * (charge d t b + Square.slotPrice d s / (↑(b^16):ℝ)^2) ≤
      charge d (t+1) b := by
  unfold charge
  rw [stepConst,← add_div,← mul_div_assoc]
  exact div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add le_rfl (Square.slotPrice_le hs)) (by positivity)) (sq_nonneg _)

def Tested (e : Extension z z' d) (P : X → Y → Matrix (Key Z d) I ℝ)
    (U : X → Finset Y) (t b : ℕ) :=
  ∀ x, ∀ y ∈ U x, ∀ H : Square.Op V d, Moment.Contractive H →
    (∀ i, H.col i ∈ positive z' x) →
    ∀ s ≤ t, Square.measure (e.opᵀ * H) (P x y) s ≤ charge d t b * Angle.mass H

variable {P : X → Y → Matrix (Key Z d) I ℝ}

theorem tested_zero (hP : ∀ x y, E (d := d) z x * P x y = 0) :
    Tested (Extension.refl z d) P U 0 b := by
  intro x y _ H _ _ s hs
  rw [Nat.eq_zero_of_le_zero hs,Square.measure_zero z x _ _ (hP x y)]
  exact mul_nonneg (charge_nn ..) (Angle.mass_nn _)

def residual (z : X → Z → ℝ) (R : X → Square.Op Z d) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) :=
  fun x y => Square.nextResidual z R (liftSize b) x (P x y)

def GoodOn (z : X → Z → ℝ) (R : X → Square.Op Z d) (b : ℕ)
    (P : X → Y → Matrix (Key Z d) I ℝ) (U : X → Finset Y) :=
  ∀ x, ∀ y ∈ U x, Moment.opLE
    (F (d := d) z x * spun (B z R (liftSize b) x * spread (P x y))) ((2:ℝ)^d / ↑(b^16))

theorem tested_succ {R : X → Square.Op Z d}
    {e : Extension (widen z R (liftSize b)) z' d}
    (ht : t+1 ≤ d) (hP : ∀ x y, E (d := d) z x * P x y = 0)
    (hgood : GoodOn z R b P U)
    (h : Tested e (residual z R b P) U t b) :
    Tested ((Extension.single z R (liftSize b)).chain e) P U (t+1) b := by
  intro x y hy H hc hp s hs
  change Square.measure ((e.op * J Z d)ᵀ * H) (P x y) s ≤ _
  rw [transpose_mul,Matrix.mul_assoc]
  cases s with
  | zero =>
    rw [Square.measure_zero z x _ _ (hP x y)]
    exact mul_nonneg (charge_nn ..) (Angle.mass_nn _)
  | succ s =>
    let D := J Z d * spread (P x y)
    let D' := D - E (d := d) (widen z R (liftSize b)) x * D
    have hr := h x y hy H hc hp s (by omega)
    change Square.measure _ (((2:ℝ)^d)⁻¹ • D') s ≤ _ at hr
    rw [Square.measure_smul,inv_pow,show ((2:ℝ)^d)^2 = 4^d by
      rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num,
      inv_mul_le_iff₀ (by positivity)] at hr
    obtain ⟨hc',hm,hp'⟩ := e.restrict H x hc hp
    apply (Square.advance_price z R (liftSize b) x (P x y) _ hc' hp' s
      (hgood x y hy)).trans
    have hv := mul_le_mul_of_nonneg_left hm
      (mul_nonneg (zero_le_one.trans (Square.slotPrice_ge d s))
        (sq_nonneg ((2:ℝ)^d / ↑(b^16))))
    apply le_trans (mul_le_mul_of_nonneg_left (add_le_add hr hv) (by norm_num : (0:ℝ) ≤ 2))
    apply le_trans _ (mul_le_mul_of_nonneg_right
      (charge_bound (t := t) (b := b) (show s ≤ d by omega)) (Angle.mass_nn H))
    rw [div_pow,show ((2:ℝ)^d)^2 = 4^d by rw [← pow_mul,Nat.mul_comm,pow_mul]; norm_num]
    exact le_of_eq (by simp only [div_eq_mul_inv]; ring)

end LogRank.Rounds
