module

public import StructureCompetition.MomentComparison.Distance

/-! The spectral positive and negative parts, with exact trace and nuclear mass. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

def plus (A : Sym E) := diagonal (axis A) (fun i => max (value A i) 0)
def minus (A : Sym E) := diagonal (axis A) (fun i => max (-value A i) 0)

theorem plus_psd (A : Sym E) : PSD (plus A) := by
  intro x
  rw [plus,diagonal_quad]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

theorem minus_psd (A : Sym E) : PSD (minus A) := by
  intro x
  rw [minus,diagonal_quad]
  exact Finset.sum_nonneg fun i _ => mul_nonneg (le_max_right _ _) (sq_nonneg _)

theorem decomposition (A : Sym E) : plus A - minus A = A := by
  apply Eq.trans _ (spectral A)
  rw [plus,minus,diagonal,diagonal,diagonal,← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  refine (sub_smul (max (value A i) 0) (max (-value A i) 0) (atom (axis A i))).symm.trans ?_
  refine congrArg (fun a : ℝ => a • atom (axis A i)) ?_
  rcases le_total (value A i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h)]
    ring
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),sub_zero]

lemma tr_diagonal {ι : Type*} [Fintype ι] (e : OrthonormalBasis ι ℝ E) (a : ι → ℝ) :
    tr (diagonal e a) = ∑ i, a i := by
  simp [diagonal,e.norm_eq_one]

theorem nuclear_parts (A : Sym E) : nuclear A = tr (plus A) + tr (minus A) := by
  rw [plus,minus,tr_diagonal,tr_diagonal,← Finset.sum_add_distrib,nuclear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rcases le_total (value A i) 0 with h|h
  · rw [max_eq_right h,max_eq_left (neg_nonneg.mpr h),abs_of_nonpos h,zero_add]
  rw [max_eq_left h,max_eq_right (neg_nonpos.mpr h),abs_of_nonneg h,add_zero]

lemma PSD.zero_of_trace {A : Sym E} (h : PSD A) (ht : tr A = 0) : A = 0 :=
  nuclear_eq_zero.mp (h.nuclear_eq.trans ht)

theorem observe_combination (Q R : Op E) (Z : Sym E) (a b : ℝ) :
    observe (a • Q + b • R) Z = a * observe Q Z + b * observe R Z := by
  rw [observe_spectral,observe_spectral Q,observe_spectral R,Finset.mul_sum,Finset.mul_sum,
    ← Finset.sum_add_distrib]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h (x : E) : quad (a • Q + b • R) x = a * quad Q x + b * quad R x := by
    change ⟪a • Q x + b • R x,x⟫ = _
    rw [inner_add_left,real_inner_smul_left,real_inner_smul_left]
    rfl
  rw [h]
  ring

lemma observe_sum (Q R : Op E) (Z : Sym E) : observe (Q+R) Z = observe Q Z + observe R Z := by
  simpa using observe_combination Q R Z 1 1

end

end StructureCompetition.MomentComparison
