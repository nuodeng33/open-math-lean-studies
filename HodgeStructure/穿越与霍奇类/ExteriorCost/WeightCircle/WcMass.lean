import WcBase

namespace WeightCircle

variable {ι : Type} [Fintype ι]
variable (p v : ι → ℝ)

def moment (k : ℕ) := ∑ i, p i * (v i)^k

theorem mp (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    0 ≤ moment p v k :=
  Finset.sum_nonneg fun i _ => mul_nonneg (hp i) (pow_nonneg (hv i) _)

theorem adjacent (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i) (k : ℕ) :
    (moment p v (k+1))^2 ≤ moment p v k * moment p v (k+2) := by
  refine block (fun i => p i * v i ^ k) (fun i => p i * v i^(k+2))
    (fun i => p i * v i^(k+1)) ?_
  intro i j
  have a := hp i
  have b := hp j
  have c := hv i
  have d := hv j
  convert show 0 ≤ p i*p j*v i^k*v j^k*(v i-v j)^2 by positivity using 1
  ring

theorem holder (hp : ∀ i, 0 ≤ p i) (hv : ∀ i, 0 ≤ v i)
    (pos : 0 < moment p v 2) :
    moment p v 2 ^ 3 ≤ moment p v 1 ^ 2 * moment p v 4 := by
  have h := adjacent p v hp hv 1
  have k := adjacent p v hp hv 2
  norm_num at h k
  apply le_of_mul_le_mul_left _ pos
  calc
    _ = (moment p v 2 ^ 2)^2 := by ring
    _ ≤ (moment p v 1 * moment p v 3)^2 := pow_le_pow_left₀ (sq_nonneg _) h _
    _ = moment p v 1 ^ 2 * moment p v 3 ^ 2 := by ring
    _ ≤ moment p v 1 ^ 2 * (moment p v 2 * moment p v 4) :=
      mul_le_mul_of_nonneg_left k (sq_nonneg _)
    _ = _ := by ring

end WeightCircle
