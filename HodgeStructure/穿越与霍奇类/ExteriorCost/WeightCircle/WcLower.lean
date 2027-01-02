import WcFlat

noncomputable section
namespace WeightCircle
variable {κ : Type} [Fintype κ]
variable (p v : κ → ℝ)

theorem low (X : Row) (q : ℝ) (hq : 0 < q) :
    q/3 ≤ q*X.g/X.a := by
  have ha : 0 < X.a := by linarith [X.high]
  apply (le_div_iff₀ ha).mpr
  have e := mul_le_mul_of_nonneg_left X.rank hq.le
  unfold Row.a
  linarith only [e]

theorem high (X : Row) (q r : ℝ) (hq : 0 < q) (r1 : r ≤ q) (r2 : r ≤ X.g^2) :
    r * (q/2 + q^2/X.budget) ≤ q^2 := by
  have u := mul_le_mul_of_nonneg_right r1 hq.le
  have t : 2*r ≤ X.budget := by unfold Row.budget Row.a; linarith [X.rank]
  have d : r * (q^2/X.budget) ≤ q^2/2 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ X.big).mpr
    linarith only [mul_le_mul_of_nonneg_left t (sq_nonneg q)]
  rw [mul_add]
  linarith only [u,d]

theorem obstruction (X : Row) (t : Match (fun _ : Unit => X) p v) (f : X.flat)
    (q : ℝ) (h : X.total = 2*q) (hq : 0 < q)
    (d : ℝ) (charge : q * X.g / X.a ≤ d * mean p v) :
    min q (X.g ^ 2) ≤ 9*d^2 := by
  let r := min q (X.g ^ 2)
  have hr : 0 ≤ r := le_min hq.le (sq_nonneg _)
  have a := (mul_le_mul_of_nonneg_left (upper p v X t f q h) hr).trans
    (high X q r hq (min_le_left _ _) (min_le_right _ _))
  have b := mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ (show 0 ≤ q/3 by positivity) ((low X q hq).trans charge) 2) hr
  have c := mul_le_mul_of_nonneg_left a (sq_nonneg d)
  change r ≤ _
  apply le_of_mul_le_mul_right _ (pow_pos hq 2)
  linarith only [b,c]

end WeightCircle
