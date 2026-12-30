import ShortLaw
import Mathlib.Analysis.Convex.Combination
import Mathlib.Analysis.LocallyConvex.Separation
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Analysis.Matrix.Normed


open Matrix Module MeasureTheory Set Finset
namespace TestCost
noncomputable section
variable {ι : Type*} [Fintype ι] [DecidableEq ι]
variable {d : ι → ℝ} {x : ι → ℝ}

def sumCost (d x : ι → ℝ) := ∑ i, d i * (x i)^2
def region (d : ι → ℝ) := {x | sumCost d x < ∑ i, d i}

omit [DecidableEq ι]
theorem isOpen_region (d : ι → ℝ) : IsOpen (region d) := by
  have h : Continuous (sumCost d) := continuous_finsetSum _ fun i _ =>
    continuous_const.mul ((continuous_apply i).pow 2)
  exact isOpen_lt h continuous_const

theorem flip (hx : x ∈ region d) : -x ∈ region d := by
  simpa [region,sumCost] using hx

theorem mix_sq (a b x y : ℝ) (ha : 0 ≤ a) (hb : 0 ≤ b) (h : a+b=1) :
    (a*x+b*y)^2 ≤ a*x^2 + b*y^2 := by
  have he : a*x^2 + b*y^2 - (a*x+b*y)^2 =
      a*b*(x-y)^2 + (1-(a+b))*(a*x^2+b*y^2) := by ring
  rw [h,sub_self,zero_mul,add_zero] at he
  exact sub_nonneg.mp (he ▸ mul_nonneg (mul_nonneg ha hb) (sq_nonneg _))

theorem convex_region (hd : ∀ i, 0 ≤ d i) : Convex ℝ (region d) := by
  intro x hx y hy a b ha hb hab
  change sumCost d x < ∑ i, d i at hx
  change sumCost d y < ∑ i, d i at hy
  change sumCost d (a • x + b • y) < ∑ i, d i
  apply lt_of_le_of_lt (b := a * sumCost d x + b * sumCost d y)
  · simp only [sumCost,Finset.mul_sum,← sum_add_distrib,Pi.add_apply,Pi.smul_apply,smul_eq_mul]
    refine sum_le_sum fun i _ => ?_
    apply (mul_le_mul_of_nonneg_left (mix_sq a b (x i) (y i) ha hb hab) (hd i)).trans
    exact le_of_eq (by ring)
  · have hh := (convex_Iio (𝕜 := ℝ) (∑ i, d i)) hx hy ha hb hab
    exact hh

def innerBox (ι : Type*) := Set.univ.pi (fun _ : ι => Set.Ioo (-1 : ℝ) 1)

theorem box_in (hd : ∀ i, 0 ≤ d i) (hh : ∃ i, 0 < d i) :
    innerBox ι ⊆ region d := by
  intro x hx
  have hsq : ∀ i, (x i)^2 < 1 := by
    intro i
    have hs := Set.mem_univ_pi.mp hx i
    nlinarith [mul_pos (sub_pos.mpr hs.2) (sub_pos.mpr hs.1)]
  obtain ⟨i,hi⟩ := hh
  change ∑ j, d j * (x j)^2 < ∑ j, d j
  apply Finset.sum_lt_sum
  · intro j _
    exact mul_le_of_le_one_right (hd j) (hsq j).le
  · exact ⟨i,mem_univ i,mul_lt_of_lt_one_right hi (hsq i)⟩

end
end TestCost
