import HalfShared
import StructureCompetition.FiniteCover
import Mathlib.Analysis.Complex.Basic
import Mathlib.Data.Fintype.Powerset
import Mathlib.Tactic.FinCases

noncomputable section
open Finset StructureCompetition
namespace HalfTest

variable {ι : Type} [Fintype ι] [DecidableEq ι]

abbrev V (ι : Type) := ι → ℂ

def bits (s : Finset ι) : V ι := fun i => if i ∈ s then 1 else 0
def cube (ι : Type) [DecidableEq ι] := Set.range (bits (ι := ι))

theorem compact : IsCompact (cube ι) := (Set.finite_range _).isCompact

omit [Fintype ι] in
theorem inhabited : (cube ι).Nonempty := ⟨_, Set.mem_range_self (∅ : Finset ι)⟩

def Normal (S : Set (V ι)) (x : ι → ℝ) : Prop :=
  totalAbs x univ = 6 ∧ ∀ z ∈ S, ∑ i, x i * (z i).re = 0

omit [DecidableEq ι] in
theorem splitSix (x : ι → ℝ) (h : totalAbs x univ = 6) :
    ∃ s : Finset ι, 3 ≤ |∑ i ∈ s, x i| := by
  let s := univ.filter fun i => 0 ≤ x i
  let t := univ.filter fun i => x i < 0
  have e : (∑ i ∈ s, x i) - (∑ i ∈ t, x i) = 6 := by
    unfold s t
    rw [sum_filter,sum_filter,← sum_sub_distrib,← h]
    apply sum_congr rfl
    intro i _
    rcases le_or_gt 0 (x i) with h|h
    · simp [h,not_lt.mpr h,abs_of_nonneg]
    · simp [h,not_le.mpr h,abs_of_neg]
  by_cases h1 : 3 ≤ ∑ i ∈ s, x i
  · exact ⟨s,h1.trans (le_abs_self _)⟩
  exact ⟨t,by linarith [neg_le_abs (∑ i ∈ t, x i)]⟩

theorem dot (x : ι → ℝ) (s : Finset ι) :
    (∑ i, x i*(bits s i).re) = ∑ i ∈ s, x i := by
  have e : ∀ i, x i*(bits s i).re = if i ∈ s then x i else 0 := by
    intro i
    by_cases g : i ∈ s <;> simp [bits,g]
  simp_rw [e]
  rw [← sum_filter]
  simp

theorem distance {S : Set (V ι)} {x : ι → ℝ} (h : Normal S x)
    (s : Finset ι) {z : V ι} (hz : z ∈ S) :
    |∑ i ∈ s, x i| ≤ 6 * dist (bits s) z := by
  have e : ∑ i, x i * (bits s i - z i).re = ∑ i ∈ s, x i := by
    simp only [Complex.sub_re,mul_sub,sum_sub_distrib,h.2 z hz,sub_zero,dot]
  rw [← e,← h.1,totalAbs,Finset.sum_mul]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  apply sum_le_sum
  intro i _
  rw [abs_mul]
  apply mul_le_mul_of_nonneg_left _ (abs_nonneg _)
  refine (Complex.abs_re_le_norm _).trans ?_
  rw [← dist_eq_norm]
  exact dist_le_pi_dist _ _ _

theorem point {B : Type} {S : B → Set (V ι)} {b : B} {x : ι → ℝ}
    (h : Normal (S b) x) (hne : (S b).Nonempty)
    (s : Finset ι) {r : ℝ} (hlo : 6*r ≤ |∑ i ∈ s, x i|) :
    r ≤ strategyErr S b (bits s) := by
  rw [strategyErr_eq_infDist_S,Metric.le_infDist hne]
  intro z hz
  linarith [distance h s hz]

end HalfTest
