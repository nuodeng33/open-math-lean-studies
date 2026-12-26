module

public import RA18.SparseContacts
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

/-! The signed pair inequality. Multiplying by the coefficients of a
single dependence gives a symmetric matrix with zero row sums and
nonnegative off-diagonal entries. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Clique
open Matrix Finset
variable {ι : Type} {S : Finset ι} {r : ℕ}

theorem laplacian (F : ι → ι → ℝ)
    (hs : ∀ i j, F i j = F j i) (hz : ∀ i, ∑ j ∈ S, F i j = 0)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → 0 ≤ F i j) (z : ι → ℝ) :
    (∑ i ∈ S, ∑ j ∈ S, F i j * (z i * z j)) ≤ 0 := by
  have he (i) (hi : i ∈ S) (j) (hj : j ∈ S) :
      F i j * (z i * z j) ≤ (F i j * z i^2 + F i j * z j^2)/2 := by
    by_cases hn : i = j
    · subst j;exact le_of_eq (by ring)
    linarith only [mul_nonneg (hp i hi j hj hn) (sq_nonneg (z i-z j))]
  have hu : (∑ i ∈ S, ∑ j ∈ S, F i j * z i^2) = 0 := by
    refine sum_eq_zero fun i _ => ?_
    rw [← sum_mul,hz,zero_mul]
  have hv : (∑ i ∈ S, ∑ j ∈ S, F i j * z j^2) = 0 := by
    rw [sum_comm]
    exact (sum_congr rfl (fun i _ => sum_congr rfl (fun j _ => by rw [hs j i]))).trans hu
  refine le_trans (sum_le_sum fun i hi => sum_le_sum (he i hi)) ?_
  simp only [← sum_div,sum_add_distrib,hu,hv]
  norm_num

theorem signed_energy (A : Matrix ι (Fin r) ℝ) (c : ι → ℝ)
    (hd : ∑ i ∈ S, c i • A i = 0)
    (hn : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → c i * c j * (A i ⬝ᵥ A j) < 0)
    (b : Fin r → ℝ) (z : ι → ℝ) (hb : ∑ i ∈ S, (c i * z i) • A i = b)
    (hp : ∀ i ∈ S, ∀ j ∈ S, i ≠ j →
      2 * (A i ⬝ᵥ A j) * (A i ⬝ᵥ b) * (A j ⬝ᵥ b) ≤ (1+sq b) * (A i ⬝ᵥ A j)^2) :
    sq b ≤ 1 := by
  let F := fun i j => c i*c j*(2*(A i ⬝ᵥ b)*(A j ⬝ᵥ b)-(1+sq b)*(A i ⬝ᵥ A j))
  have hs : ∀ i j, F i j = F j i := by
    intro i j
    unfold F
    rw [dotProduct_comm (A j) (A i)]
    ring
  have hz (i) : ∑ j ∈ S, F i j = 0 := by
    have he := congrArg (fun v => v ⬝ᵥ b) hd
    have hu := congrArg (fun v => A i ⬝ᵥ v) hd
    simp only [sum_dotProduct,dotProduct_sum,smul_dotProduct,dotProduct_smul,smul_eq_mul,
      zero_dotProduct,dotProduct_zero] at he hu
    calc
      _ = c i*(2*(A i ⬝ᵥ b)*(∑ j ∈ S, c j*(A j ⬝ᵥ b)) -
            (1+sq b)*(∑ j ∈ S, c j*(A i ⬝ᵥ A j))) := by
        simp only [mul_sum, mul_sub,← sum_sub_distrib]
        exact sum_congr rfl fun j _ => by unfold F;ring
      _ = 0 := by rw [he,hu];ring
  have hpos (i) (hi : i ∈ S) (j) (hj : j ∈ S) (hne : i ≠ j) : 0 ≤ F i j := by
    apply le_of_mul_le_mul_left _ (neg_pos.mpr (hn i hi j hj hne))
    unfold F
    linarith only [mul_le_mul_of_nonneg_left (hp i hi j hj hne) (sq_nonneg (c i*c j))]
  have hsum := laplacian F hs hz hpos z
  have hl : 2*(b ⬝ᵥ b)*(b ⬝ᵥ b)-(1+sq b)*(b ⬝ᵥ b) ≤ 0 := by
    apply le_trans _ hsum
    calc
      _ = 2*((∑ i ∈ S, (c i*z i) • A i) ⬝ᵥ b) *
          ((∑ i ∈ S, (c i*z i) • A i) ⬝ᵥ b) -
          (1+sq b)*((∑ i ∈ S, (c i*z i) • A i) ⬝ᵥ ∑ i ∈ S, (c i*z i) • A i) := by rw [hb]
      _ ≤ _ := by
        simp only [sum_dotProduct,smul_dotProduct,dotProduct_sum,dotProduct_smul,smul_eq_mul,
          mul_sum,sum_mul,← sum_sub_distrib]
        exact le_of_eq (sum_congr rfl fun i _ => sum_congr rfl fun j _ => by
          unfold F
          rw [dotProduct_comm (A j) (A i)]
          ring)
  rw [← sq_dot] at hl
  by_contra! hgt
  linarith only [hl,mul_pos (zero_lt_one.trans hgt) (sub_pos.mpr hgt)]

end RA18.Weight.Clique
