module

public import RankCompetition.NR01.TransferLocalRays

/-! The nonnegative factorization can use different mass rows.
The two-ray inequalities only involve active labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.NR01.Transfer
open RankCompetition.NR01.Odd Odd.Slice Quadratic

namespace LocalRays

variable {n r : ℕ} [NeZero n] {p : Pair n r} {x : LiftVertices p} (R : LocalRays p x)

def cost := interaction R.a R.b R.rate

lemma cost_symm (i j) : R.cost i j = R.cost j i := interaction_symm _ _ _ _ _

lemma cost_zero {i} (hi : x.val i ≠ 0) (j) : R.cost i j = 0 := by
  unfold cost interaction a b rate
  rw [R.inactive i hi,coordA,coordB,sub_self,map_zero,map_zero,sub_self]
  ring

lemma cost_diag (hx : deficit p x = 0) (i) : R.cost i i = deficit p (R.next i) := by
  by_cases hi : x.val i = 0
  · rw [cost,interaction,rate,R.ends i hi,sub_zero,div_self (R.starts i).ne']
    unfold a b
    linarith only [coord_deficit hx (R.next i)]
  rw [R.cost_zero hi,R.inactive i hi,hx]

lemma radial_nonneg (hn : 3 ≤ n) (hx : deficit p x = 0) (i) : 0 ≤ R.a i := by
  unfold a
  nlinarith only [coord_deficit hx (R.next i),deficit_nonneg hn p (R.next i),
    sq_nonneg (coordA p x (R.next i)),sq_nonneg (coordB p x (R.next i))]

lemma equal_drop (hn : 3 ≤ n) (hx : deficit p x = 0) {i j}
    (hi : x.val i = 0) (hj : x.val j = 0) (he : R.drop i = R.drop j) : 0 ≤ R.cost i j := by
  have ha : R.rate i j = 1 := by
    rw [rate,he,R.ends j hj,sub_zero,div_self (R.starts j).ne']
  have hb : R.rate j i = 1 := by
    rw [rate,← he,R.ends i hi,sub_zero,div_self (R.starts i).ne']
  rw [cost,interaction,ha,hb]
  have hu : 0 ≤ 2 * R.a i - R.a i ^ 2 - R.b i ^ 2 := by
    rw [a,b,coord_deficit hx]
    exact deficit_nonneg hn _ _
  have hv : 0 ≤ 2 * R.a j - R.a j ^ 2 - R.b j ^ 2 := by
    rw [a,b,coord_deficit hx]
    exact deficit_nonneg hn _ _
  linarith only [hu,hv,sq_nonneg (R.a i-R.a j),sq_nonneg (R.b i-R.b j)]

lemma mass_bound (hn : 3 ≤ n) (hx : deficit p x = 0) {i j}
    (hc : 0 ≤ R.cost i j) :
    0 ≤ interaction (fun k => R.a k / R.scale k) (fun k => R.b k / R.scale k)
      R.massRow i j := by
  have ht (k l) : 0 ≤ R.a k / R.scale k *
      (if R.drop k = l then (x.val (R.drop k))⁻¹ else 0) := by
    apply mul_nonneg (div_nonneg (R.radial_nonneg hn hx k) (R.scale_pos k).le)
    split
    · exact inv_nonneg.mpr (R.starts k).le
    exact le_rfl
  have he := div_nonneg hc (mul_pos (R.scale_pos i) (R.scale_pos j)).le
  unfold cost interaction at he
  unfold interaction massRow
  apply le_trans (add_nonneg (add_nonneg he (ht i j)) (ht j i))
  exact le_of_eq (by ring)

theorem lower (hn : 3 ≤ n) (hx : deficit p x = 0)
    (hc : ∀ i j, x.val i = 0 → x.val j = 0 → R.drop i ≠ R.drop j → 0 ≤ R.cost i j) :
    prediction n ≤ r := by
  refine lower_polar hn hx (fun k => R.a k / R.scale k) (fun k => R.b k / R.scale k)
    R.massRow ?_ ?_ R.mass_one ?_
  · intro y
    rw [← R.sum_a y]
    exact sum_congr rfl fun _ _ => by unfold weight;ring
  · intro y
    rw [← R.sum_b y]
    exact sum_congr rfl fun _ _ => by unfold weight;ring
  intro i j
  apply R.mass_bound hn hx
  by_cases hi : x.val i = 0
  · by_cases hj : x.val j = 0
    · by_cases he : R.drop i = R.drop j
      · exact R.equal_drop hn hx hi hj he
      exact hc i j hi hj he
    rw [R.cost_symm,R.cost_zero hj]
  rw [R.cost_zero hi]

end LocalRays
end RankCompetition.NR01.Transfer
