import GalePlane

open MeasureTheory Set Filter
open scoped Classical
noncomputable section
namespace GaleCharge


variable {I : Type} [Fintype I] (v : I → Vec) (B : I → Block)

def trace (x : C × C) : ℝ := ∑ i, (B i).wave (line (v i) x)
def survivors := Finset.univ.filter fun i => (B i).drift ≠ 0

theorem energy (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0) :
    ∫ x, (trace v B x)^2 ∂μ = ∑ i, (B i).power := by
  let f := fun i x => (B i).wave (line (v i) x)
  have hi (i j : I) : Integrable (fun x => f i x * f j x) μ := by
    have hj : Integrable (f j) μ :=
      ((one_measure (hn j)).integrable_comp (B j).int.aestronglyMeasurable).2 (B j).int
    exact hj.bdd_mul ((B i).meas.comp (one_measure (hn i)).measurable).aestronglyMeasurable
      (.of_forall fun _ => (B i).bdd _)
  change (∫ x, (∑ i, f i x)^2 ∂μ) = _
  simp_rw [sq, Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum]
  · refine Finset.sum_congr rfl fun i _ => ?_
    rw [integral_finsetSum _ (fun j _ => hi i j), Finset.sum_eq_single i]
    · exact diagonal (B i) (hn i)
    · exact fun j _ hji => orthogonal (B i) (B j) (hd i j hji.symm)
    · simp
  · exact fun i _ => integrable_finsetSum _ fun j _ => hi i j

theorem sum_floor :
    (∑ i, (B i).floorCost) = ((survivors B).card : ℝ)/12 := by
  unfold survivors Block.floorCost
  have h (i : I) :
      (if (B i).drift = 0 then (0 : ℝ) else 1 / 12) =
      (if (B i).drift ≠ 0 then 1 / 12 else 0) := by
    by_cases hh : (B i).drift = 0 <;> simp [hh]
  rw [Finset.sum_congr rfl (fun i _ => h i), ← Finset.sum_filter,
    Finset.sum_const, nsmul_eq_mul]
  ring

theorem saturation (hn : ∀ i, v i ≠ 0) (hd : ∀ i j, i ≠ j → det (v i) (v j) ≠ 0)
    (ht : ∀ᵐ x ∂μ, (trace v B x)^2 = 1/4) :
    (survivors B).card ≤ 3 ∧ (3 ≤ (survivors B).card → ∀ i, (B i).simple) := by
  have eq : (∑ i, (B i).power) = 1/4 := by
    rw [← energy v B hn hd, integral_congr_ae ht]
    simp
  have le (i : I) (_ : i ∈ Finset.univ) := (B i).lower.1
  have low := Finset.sum_le_sum le
  rw [sum_floor B, eq] at low
  constructor
  · have : ((survivors B).card : ℝ) ≤ 3 := by linarith
    exact_mod_cast this
  · intro hc i
    have high : (3 : ℝ) ≤ (survivors B).card := by exact_mod_cast hc
    apply (B i).lower.2
    by_contra ne
    have strict := Finset.sum_lt_sum le
      ⟨i, Finset.mem_univ i, lt_of_le_of_ne (B i).lower.1 (Ne.symm ne)⟩
    rw [sum_floor B, eq] at strict
    linarith

end GaleCharge
