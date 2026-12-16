import MAISO4Coercive

/-! # Uniform reduction to a compact box before minimizing
Truncation does not assume that a global optimizer already exists. -/
open MeasureTheory Set
open scoped BigOperators Classical Topology
namespace MAIS.O4.Rank
noncomputable section

open SparseUniform O4FirstCap
variable {n m : ℕ} {S c : ℝ}



theorem reduce_weights (hS : 0 ≤ S) (hu : S < 1) (hc : 0 ≤ c)
    (W : Net n m) (b : X m) (hcap : gramCap W c) (J : Finset (Fin m)) :
    ∃ U : Net n m, ∃ a : X m, gramCap U c ∧ tiedRisk S U a ≤ tiedRisk S W b ∧
      ∀ i ∈ J, (U.transpose * U) i i ≤ K S := by
  induction J using Finset.induction_on with
  | empty => exact ⟨W,b,hcap,le_rfl,by simp⟩
  | @insert i J hij ih =>
    obtain ⟨V,d,hV,hl,hJ⟩ := ih
    by_cases hi : (V.transpose * V) i i ≤ K S
    · exact ⟨V,d,hV,hl,by rw [Finset.forall_mem_insert]; exact ⟨hi,hJ⟩⟩
    have ho : perpendicular V i 0 := fun j _ => by simp
    obtain ⟨a,ha,hr⟩ := replace_column hS hu.le d ho ((1-S)/2)
    refine ⟨swapIn V i 0,a,swap_cap hc hV ho, le_trans ?_ hl,?_⟩
    · rw [tied_total,tied_total]
      refine Finset.sum_le_sum fun j _ => ?_
      by_cases hj : j = i
      · subst j
        rw [deleted_row V hS hu.le ha]
        exact (row_high hS hu (not_le.mp hi).le d).le
      exact hr j hj
    · rw [Finset.forall_mem_insert]
      constructor
      · rw [self_gram,zero_dotProduct]
        exact zero_le_one.trans (K_large hS hu)
      · intro j hj
        have hj' : j ≠ i := by rintro rfl; exact hij hj
        rw [unchanged _ _ hj' hj']
        exact hJ j hj

theorem gram_abs {W : Net n m} (hc : c ≤ 1) (hcap : gramCap W c)
    (hdiag : ∀ i, (W.transpose * W) i i ≤ K S) (i j : Fin m) :
    |(W.transpose * W) i j| ≤ K S := by
  have hn (k : Fin m) : 0 ≤ (W.transpose * W) k k :=
    by simp only [Matrix.mul_apply, Matrix.transpose_apply]; exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _
  by_cases he : i = j
  · subst j; rw [abs_of_nonneg (hn i)]; exact hdiag i
  calc
    _ ≤ _ := hcap i j he
    _ ≤ 1 * Real.sqrt (K S) * Real.sqrt (K S) := by
      refine mul_le_mul ?_ (Real.sqrt_le_sqrt (hdiag j)) (by positivity) (by positivity)
      exact mul_le_mul hc (Real.sqrt_le_sqrt (hdiag i)) (by positivity) zero_le_one
    _ = K S := by rw [one_mul, Real.mul_self_sqrt ((hn i).trans (hdiag i))]

theorem weight_abs {W : Net n m} (hS : 0 ≤ S) (hu : S < 1)
    (hdiag : ∀ i, (W.transpose * W) i i ≤ K S) (r : Fin n) (i : Fin m) :
    |W r i| ≤ K S := by
  have he : W r i * W r i ≤ ∑ k, W k i * W k i :=
    Finset.single_le_sum (f := fun k => W k i * W k i) (fun k _ => mul_self_nonneg _) (Finset.mem_univ r)
  have hd : W r i * W r i ≤ K S := he.trans (hdiag i)
  rw [abs_le]
  have hk := K_large hS hu
  constructor <;> nlinarith [sq_nonneg (W r i - 1/2),sq_nonneg (W r i + 1/2)]

def clipBias (H y : ℝ) := max (-H) (min (1+H) y)

theorem clipBias_err {H x z : ℝ} (hx : x ∈ Icc (0:ℝ) 1) (hz : |z| ≤ H) (d : ℝ) :
    (x - relu (clipBias H d + z))^2 ≤ (x - relu (d+z))^2 := by
  have hh := (abs_nonneg _).trans hz
  obtain ⟨hl,hr⟩ := abs_le.mp hz
  unfold clipBias
  rcases le_total (1+H) d with hd|hd
  · rw [min_eq_left hd,max_eq_right (by linarith),relu,relu,
      max_eq_right (by linarith),max_eq_right (by linarith)]
    have hlt : 0 ≤ d+z-x := by linarith [hx.2]
    have hle : 0 ≤ 1+H+z-x := by linarith [hx.2]
    nlinarith [mul_nonneg (sub_nonneg.mpr hd) (add_nonneg hlt hle)]
  · rw [min_eq_right hd]
    rcases le_total (-H) d with hd'|hd'
    · rw [max_eq_right hd']
    · rw [max_eq_left hd',relu,relu,max_eq_left (by linarith),max_eq_left (by linarith)]

theorem clip_cost {W : Net n m} (hS : 0 ≤ S) (hu : S < 1) (hc : c ≤ 1) (hcap : gramCap W c)
    (hdiag : ∀ i, (W.transpose * W) i i ≤ K S) (b : X m) :
    tiedRisk S W (clipBias (m*K S) ∘ b) ≤ tiedRisk S W b := by
  rw [tied_total,tied_total]
  refine Finset.sum_le_sum fun i _ => integral_mono_ae
    (input_integrable hS hu.le (err_cont _ _ _)) (input_integrable hS hu.le (err_cont _ _ _)) ?_
  filter_upwards [inputLaw_ae_unit m hS hu.le] with x hx
  apply clipBias_err ⟨hx.1 i,hx.2 i⟩
  calc
    _ ≤ _ := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ : Fin m, K S := by
      refine Finset.sum_le_sum fun j _ => ?_
      have hj : 0 ≤ x j := hx.1 j
      rw [abs_mul,abs_of_nonneg hj]
      exact (mul_le_of_le_one_right (abs_nonneg _) (hx.2 j)).trans (gram_abs hc hcap hdiag i j)
    _ = (m:ℝ)*K S := by simp

#print axioms reduce_weights
#print axioms clip_cost

end
end MAIS.O4.Rank
