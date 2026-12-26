module

public import RA18.SparsePositiveChart
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! A weighted factorization of the tight slack. The edge (i,j)
compares the i-th basis coordinate with the j-th exterior row. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Positive
open Matrix Finset
open scoped Classical
variable {ι κ : Type} [Fintype ι] [Fintype κ]
  {C : Matrix κ ι ℝ} {d : ι → ℝ} {e : κ → ℝ} {x : ι → ℝ}

def flux (C : Matrix κ ι ℝ) (e : κ → ℝ) (x : ι → ℝ) (i : ι) (j : κ) : ℝ :=
  e j * ((C *ᵥ x) j * C j i) / x i

def ratio (C : Matrix κ ι ℝ) (x : ι → ℝ) (i : ι) (j : κ) : ℝ :=
  x i / (C *ᵥ x) j

def edges (C : Matrix κ ι ℝ) (e : κ → ℝ) (x : ι → ℝ) : Matrix (ι × κ) ι ℝ :=
  Matrix.of fun p => Real.sqrt (flux C e x p.1 p.2) •
    (Pi.single p.1 1 - ratio C x p.1 p.2 • C p.2)

omit [Fintype κ] in
theorem flux_nn (hc : Spread C) (he : ∀ j, 0 < e j) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (i : ι) (j : κ) : 0 ≤ flux C e x i j :=
  div_nonneg (mul_nonneg (he j).le (mul_nonneg (hb j).le (hc.nonneg j i))) (hx i).le

theorem row_sum (hp : ∀ y, 0 ≤ energy C d e y) (hz : energy C d e x = 0)
    (hx : ∀ i, 0 < x i) (i : ι) : ∑ j, flux C e x i j = 1-d i := by
  unfold flux
  rw [← sum_div,← stationary hp hz,mul_div_cancel_right₀ _ (hx i).ne']

omit [Fintype κ] in
theorem flux_ratio (e : κ → ℝ) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (i : ι) (j : κ) :
    flux C e x i j * ratio C x i j = e j * C j i := by
  unfold ratio flux
  have hi := hx i
  have hj := hb j
  field_simp

omit [Fintype κ] in
theorem col_sum (e : κ → ℝ) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (j : κ) :
    ∑ i, flux C e x i j * (ratio C x i j)^2 = e j := by
  have hh (i : ι) : flux C e x i j * (ratio C x i j)^2 =
      e j * (C j i * x i) / (C *ᵥ x) j := by
    rw [pow_two,← mul_assoc,flux_ratio e hx hb,ratio]
    ring
  simp_rw [hh]
  rw [← sum_div,← mul_sum]
  exact mul_div_cancel_right₀ _ (hb j).ne'

omit [Fintype κ] in
theorem edge_sq (hc : Spread C) (he : ∀ j, 0 < e j) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (y : ι → ℝ) (i : ι) (j : κ) :
    ((edges C e x *ᵥ y) (i,j))^2 =
      flux C e x i j * (y i - ratio C x i j * (C *ᵥ y) j)^2 := by
  unfold edges mulVec
  simp only [of_apply,smul_dotProduct,smul_eq_mul,sub_dotProduct,single_dotProduct,
    one_mul,mul_pow,Real.sq_sqrt (flux_nn hc he hx hb i j)]

omit [Fintype κ] in
private theorem column_energy (e : κ → ℝ) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (y : ι → ℝ) (j : κ) :
    (∑ i, flux C e x i j * (y i - ratio C x i j * (C *ᵥ y) j)^2) =
      (∑ i, flux C e x i j * (y i)^2) - e j * ((C *ᵥ y) j)^2 := by
  have hh (i : ι) : flux C e x i j * (y i - ratio C x i j * (C *ᵥ y) j)^2 =
      flux C e x i j * (y i)^2 - (C j i*y i)*(2*e j*(C *ᵥ y) j) +
        (flux C e x i j * (ratio C x i j)^2)*((C *ᵥ y) j)^2 := by
    have hf := congrArg (fun z => 2 * y i * (C *ᵥ y) j * z) (flux_ratio e hx hb i j)
    linarith only [hf]
  simp_rw [hh]
  rw [sum_add_distrib,sum_sub_distrib,← sum_mul,← sum_mul,col_sum e hx hb]
  rw [show (∑ i, C j i * y i) = (C *ᵥ y) j from rfl]
  ring

theorem factor (hc : Spread C) (he : ∀ j, 0 < e j) (hp : ∀ y, 0 ≤ energy C d e y)
    (hz : energy C d e x = 0) (hx : ∀ i, 0 < x i)
    (hb : ∀ j, 0 < (C *ᵥ x) j) (y : ι → ℝ) :
    sq (edges C e x *ᵥ y) = energy C d e y := by
  rw [sq,Fintype.sum_prod_type,sum_comm]
  simp_rw [edge_sq hc he hx hb,column_energy e hx hb y]
  rw [sum_sub_distrib,sum_comm]
  simp_rw [← sum_mul,row_sum hp hz hx]
  rfl

end RA18.Weight.Positive
