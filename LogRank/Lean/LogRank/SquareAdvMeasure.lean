module

public import LogRank.SquareSlotShort

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Square

open Equiv Finset Matrix
open Jet Compression

variable {X Z I L : Type} [Fintype Z] [Fintype I] [Fintype L] {d : ℕ}

/-- Total energy of the reads of an indexed family of polynomials. -/
def measure (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ) (s : ℕ) : ℝ :=
  ∑ i, en (read H (p.col i) s)

theorem measure_nn (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ) (s : ℕ) :
    0 ≤ measure H p s :=
  sum_nonneg fun _ _ => en_nn _

omit [Fintype L] in
theorem read_coeff_smul (H : Matrix (Key Z d) L ℝ) (p : Key Z d → ℝ)
    (s : ℕ) (a : ℝ) :
    read H (a • p) s = a • read H p s := by
  ext y
  simp only [read,Pi.smul_apply,smul_dotProduct]

theorem measure_smul (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ)
    (s : ℕ) (a : ℝ) :
    measure H (a • p) s = a^2 * measure H p s := by
  simp only [measure,col_smul,Pi.smul_apply,read_coeff_smul,en_factor,mul_sum]

theorem measure_zero (z : X → Z → ℝ) (x : X) (H : Matrix (Key Z d) L ℝ)
    (p : Matrix (Key Z d) I ℝ) (hp : E (d := d) z x * p = 0) :
    measure H p 0 = 0 := by
  refine sum_eq_zero fun i _ => ?_
  have he : p.col i (empty Z d) = 0 := by
    rw [← E_empty z x (p.col i)]
    exact congrArg (fun M : Matrix (Key Z d) I ℝ => M (empty Z d) i) hp
  rw [en_sum]
  exact sum_eq_zero fun y _ => by rw [read_nil,he,zero_pow (by decide : 2 ≠ 0)]

theorem measure_cost (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ)
    (hc : Moment.Contractive H) {s : ℕ} (hs : s ≤ d) :
    measure H p s ≤ cutFee d * Angle.mass p := by
  rw [measure,mass_cols,mul_sum]
  exact sum_le_sum fun i _ => (read_bound hc (p.col i) s).trans
    (mul_le_mul_of_nonneg_right (pow_le_pow_right₀
      (one_le_pow₀ (by norm_num)) hs) (en_nn _))

theorem measure_add (H : Matrix (Key Z d) L ℝ) (p q : Matrix (Key Z d) I ℝ)
    (s : ℕ) :
    measure H (p+q) s ≤ 2 * (measure H p s + measure H q s) := by
  have he (i : I) : read H ((p+q).col i) s = read H (p.col i) s + read H (q.col i) s := by
    ext y
    simp only [read,col_add,Pi.add_apply,add_dotProduct]
  rw [measure,measure,measure,← sum_add_distrib,mul_sum]
  exact sum_le_sum fun i _ => (congrArg en (he i)).trans_le (en_add _ _)

theorem measure_entries (H : Matrix (Key Z d) L ℝ) (p : Matrix (Key Z d) I ℝ)
    (s : ℕ) :
    measure H p s = ∑ i, ∑ y, read H (p.col i) s y ^ 2 := by
  simp only [measure,en_sum]

end LogRank.Square
