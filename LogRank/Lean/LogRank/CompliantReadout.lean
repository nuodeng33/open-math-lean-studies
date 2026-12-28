module

public import LogRank.PolarTest

/-! One common dictionary from a norm-balanced factorization.
The prescribed column for a cell may vanish at other agreeing rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Angle

open Finset Matrix
variable {I J X Y Z : Type} [Fintype I] [Fintype J] [Fintype X] [Fintype Y] [Fintype Z]
  {A B C D H G P Q R S T U V : Matrix I I ℝ} {M : Matrix I J ℝ}

open Real
variable {a b t : ℝ} {z : X → Z → ℝ} {p : X → ℝ}


open Module
variable {U₀ V₀ : Functions X} {f : X → Y → Bool} {u m k r : ℕ}


def unitRows (B : Matrix X Z ℝ) (u : ℕ) (i : X) :=
  (√(u:ℝ)/√(B i ⬝ᵥ B i)) • B i

omit [Fintype X] in
theorem unitRows_bound (B : Matrix X Z ℝ) (u : ℕ) (i : X) :
    unitRows B u i ⬝ᵥ unitRows B u i ≤ u := by
  rw [unitRows,smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,
    div_pow,sq_sqrt (Nat.cast_nonneg _),sq_sqrt (nn _)]
  rcases (nn (B i)).eq_or_lt with h|h
  · simp [← h]
  exact (div_mul_cancel₀ _ h.ne').le

def Compliant (f : X → Y → Bool) (M : Matrix X (X × Y) ℝ) :=
  ∀ i x y, f i y ≠ f x y → M i (x,y) = 0

variable {B : Matrix X Z ℝ} {C : Matrix Z (X × Y) ℝ}
    {x : X} {y : Y} {M : Matrix X (X × Y) ℝ}

omit [Fintype X] [Fintype Y] in
theorem compliant_cheap (hu : 0 < u) (hc : Compliant f M) (he : M = B*C)
    (hx : M x (x,y) ≠ 0)
    (ht : (B x ⬝ᵥ B x) * (C.col (x,y) ⬝ᵥ C.col (x,y)) ≤ (u:ℝ)^2 * (M x (x,y))^2) :
    Cheap u f (unitRows B u) x y := by
  have hh (i : X) : B i ⬝ᵥ C.col (x,y) = M i (x,y) := by rw [he]; rfl
  have hv := cs (B x) (C.col (x,y))
  rw [hh x] at hv
  have hp := pos_of_mul_pos_left ((sq_pos_of_ne_zero hx).trans_le hv) (nn _)
  have hu' : 0 < (u:ℝ) := by exact_mod_cast hu
  let a := (√(B x ⬝ᵥ B x)/(√(u:ℝ)*M x (x,y))) • C.col (x,y)
  apply cheap_linear a
  · unfold a
    rw [smul_dotProduct,dotProduct_smul,smul_eq_mul,smul_eq_mul,← mul_assoc,← sq,div_pow,
      mul_pow,sq_sqrt hp.le,sq_sqrt hu'.le,div_mul_eq_mul_div,
      div_le_iff₀ (mul_pos hu' (sq_pos_of_ne_zero hx))]
    linarith only [ht]
  · unfold a
    rw [unitRows,smul_dotProduct,dotProduct_smul,hh,smul_eq_mul,smul_eq_mul]
    field_simp
  intro i hi
  unfold a
  rw [unitRows,smul_dotProduct,dotProduct_smul,hh,hc i x y hi,smul_zero,smul_zero]

omit [Fintype X] [Fintype Y] in
theorem compliant_payment (hu : 0 < u) (hc : Compliant f M) (he : M = B*C)
    (hf : ¬ Cheap u f (unitRows B u) x y) (w : ℝ) :
    2 * u * |M x (x,y) * w| ≤ (B x ⬝ᵥ B x) * w^2 + C.col (x,y) ⬝ᵥ C.col (x,y) := by
  let a := B x ⬝ᵥ B x
  let b := C.col (x,y) ⬝ᵥ C.col (x,y)
  have ha : 0 ≤ a := nn _
  have hb : 0 ≤ b := nn _
  change _ ≤ a*w^2+b
  by_cases hz : M x (x,y) = 0
  · rw [hz,zero_mul,abs_zero,mul_zero]; positivity
  have hh : (u:ℝ)^2 * (M x (x,y))^2 ≤ a*b :=
    le_of_not_ge (fun h => hf (compliant_cheap hu hc he hz h))
  apply le_of_sq_le_sq _ (by positivity)
  rw [mul_pow,sq_abs,mul_pow]
  nlinarith only [sq_nonneg (a*w^2-b),mul_le_mul_of_nonneg_right hh (sq_nonneg w)]

end LogRank.Angle
