import ParityLattice

/-! Physical K, balance, initial and terminal comparison for the v1 ray.
    The integer calculation is exactly the donor theorem, normalization
    here includes the actual probability weights at all L² sites. -/
noncomputable section
namespace MAIS.CoinLine.Parity.Original
open Mixed Finset Real

def V : Hidden := (-255/827,1/827,-5/(12*827))
def Kval : ℝ := 226266934221247711/55251663062913440064
def ray (r : ℝ) : Hidden := r • V

theorem label_eq (i : Site) : (labelZ i : ℝ) = label i := by
  unfold labelZ label;split <;> norm_num

theorem ray_height (r : ℝ) (i : Site) :
    g (ray r) i = r/9924*(H i:ℝ) := by
  simp only [ray,V,g,gate,x,H,Length827Grid.height,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
  push_cast;ring

theorem base_weight (i : Site) :
    weight eps i = eps/827^2/308947*(308947+if c i = L then (762055129:ℝ) else 0) := by
  simp only [weight,(encoded i).2.2.2.2]
  split <;> norm_num [eps,L]

theorem integral (f : Axis) :
    ∑ i : Site, weight eps i*(cell f i : ℝ) =
      eps/827^2/308947*(Length827Grid.weighted f : ℝ) := by
  have htop := row_bridge f (k:=L) (by decide) le_rfl
  unfold stratum at htop
  have hn (i : Site) :
      weight eps i*(cell f i:ℝ) =
      eps/827^2/308947*(308947*(cell f i:ℝ)+762055129*
        (if c i=L then (cell f i:ℝ) else 0)) := by
    rw [base_weight]
    split <;> ring
  simp_rw [hn]
  rw [←mul_sum,sum_add_distrib,←mul_sum,←mul_sum,←sum_filter,
    ← Int.cast_sum,← Int.cast_sum,grid_bridge,htop]
  have hA : Length827Grid.A = -762055129 := Length827Grid.totals .balance
  rw [Length827Grid.weighted,hA,Length827Grid.weighted_totals.1]
  norm_num only [Int.cast_sub,Int.cast_mul,Int.cast_neg,Int.cast_ofNat]
  rw [neg_mul,sub_neg_eq_add]
  rfl

theorem signed_cell {r : ℝ} (hr : 0 ≤ r) (i : Site) :
    weight eps i * label i * max (g (ray r) i) 0 =
      r/9924 * (weight eps i * (cell .balance i:ℝ)) := by
  rw [ray_height,cell]
  by_cases h : 0 ≤ H i
  · have hp : 0 ≤ (H i:ℝ) := by exact_mod_cast h
    rw [if_pos h,max_eq_left (by positivity : 0 ≤ r/9924*(H i:ℝ))]
    simp only [Length827Grid.term,Int.cast_mul,label_eq,H]
    ring
  · have hp : (H i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    rw [if_neg h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp)]
    simp

theorem square_cell {r : ℝ} (hr : 0 ≤ r) (i : Site) :
    weight eps i * max (g (ray r) i) 0 ^ 2 =
      (r/9924)^2 * (weight eps i * (cell .square i:ℝ)) := by
  rw [ray_height,cell]
  by_cases h : 0 ≤ H i
  · have hp : 0 ≤ (H i:ℝ) := by exact_mod_cast h
    rw [if_pos h,max_eq_left (by positivity : 0 ≤ r/9924*(H i:ℝ))]
    simp only [Length827Grid.term,Int.cast_pow,H]
    ring
  · have hp : (H i:ℝ) ≤ 0 := by exact_mod_cast (not_le.mp h).le
    rw [if_neg h,max_eq_right (mul_nonpos_of_nonneg_of_nonpos (by positivity) hp)]
    simp

theorem balanced_ray {r : ℝ} (hr : 0 ≤ r) : balanced (ray r) := by
  unfold balanced
  simp_rw [signed_cell hr]
  have hz : Length827Grid.weighted .balance = 0 := Length827Grid.weighted_totals.2.2.2.2.2.2.1
  rw [←mul_sum,integral,hz,Int.cast_zero,mul_zero,mul_zero]

theorem curvature_ray {r : ℝ} (hr : 0 ≤ r) (η : ℝ) :
    limitQ η (ray r) = η*r^2*Kval := by
  unfold limitQ
  simp_rw [square_cell hr]
  rw [←mul_sum,integral]
  have hx : Length827Grid.weighted .square =
      308947*3010908870805+762055129*560839139 := by
    simp only [Length827Grid.weighted,Length827Grid.A,Length827Grid.totals,Length827Grid.top_totals]
    decide +kernel
  rw [hx]
  norm_num [Kval,eps]
  ring

end MAIS.CoinLine.Parity.Original
