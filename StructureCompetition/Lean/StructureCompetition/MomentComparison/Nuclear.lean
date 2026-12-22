module

public import StructureCompetition.MomentComparison.Spectral

/-! Nuclear norm and its dual witness, defined directly by the real spectral theorem. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]

def nuclear (Z : Sym E) := ∑ i, |value Z i|

lemma nuclear_nonneg (Z : Sym E) : 0 ≤ nuclear Z :=
  Finset.sum_nonneg fun _ _ => abs_nonneg _

lemma PSD.nuclear_eq {Z : Sym E} (hz : PSD Z) : nuclear Z = tr Z := by
  rw [nuclear,tr_spectral]
  exact Finset.sum_congr rfl fun i _ => abs_of_nonneg (PSD.iff.mp hz i)

@[simp] lemma nuclear_atom (x : E) : nuclear (atom x) = ‖x‖^2 :=
  (PSD.atom x).nuclear_eq.trans (tr_atom x)

theorem observe_le (Q : Op E) (Z : Sym E) : |observe Q Z| ≤ ‖Q‖ * nuclear Z := by
  rw [observe_spectral,nuclear,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm ‖Q‖]
  exact mul_le_mul_of_nonneg_left (by simpa [(axis Z).norm_eq_one] using quad_norm Q (axis Z i))
    (abs_nonneg _)

lemma observe_unit {Q : Op E} (h : ‖Q‖ ≤ 1) (Z : Sym E) : |observe Q Z| ≤ nuclear Z :=
  (observe_le _ _).trans (mul_le_of_le_one_left (nuclear_nonneg _) h)

theorem nuclear_attained (Z : Sym E) :
    ∃ Q : Sym E, ‖(Q : Op E)‖ ≤ 1 ∧ observe Q Z = nuclear Z := by
  let a := fun i => if 0 ≤ value Z i then (1:ℝ) else -1
  refine ⟨diagonal (axis Z) a,diagonal_norm zero_le_one (by intro i; unfold a; split <;> simp),?_⟩
  rw [observe_spectral,nuclear]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [quad,diagonal_axis,real_inner_smul_left,real_inner_self_eq_norm_sq,(axis Z).norm_eq_one]
  dsimp only [a]
  split_ifs with h
  · simp [abs_of_nonneg h]
  · simp [abs_of_neg (lt_of_not_ge h)]

theorem nuclear_max (Z : Sym E) :
    IsGreatest {v : ℝ | ∃ Q : Sym E, ‖(Q : Op E)‖ ≤ 1 ∧ observe Q Z = v} (nuclear Z) := by
  refine ⟨nuclear_attained Z,?_⟩
  rintro _ ⟨Q,h,rfl⟩
  exact (le_abs_self _).trans (observe_unit h _)

lemma nuclear_add (A B : Sym E) : nuclear (A+B) ≤ nuclear A + nuclear B := by
  obtain ⟨Q,h,he⟩ := nuclear_attained (A+B)
  rw [← he,map_add]
  exact add_le_add ((le_abs_self _).trans (observe_unit h _))
    ((le_abs_self _).trans (observe_unit h _))

lemma nuclear_scale (a : ℝ) (A : Sym E) : nuclear (a • A) = |a| * nuclear A := by
  obtain ⟨Q,h,he⟩ := nuclear_attained (a • A)
  obtain ⟨R,h',he'⟩ := nuclear_attained A
  refine le_antisymm ?_ ?_
  · rw [map_smul,smul_eq_mul] at he
    rw [← he]
    refine (le_abs_self _).trans ?_
    rw [abs_mul]
    exact mul_le_mul_of_nonneg_left (observe_unit h A) (abs_nonneg _)
  · have h0 := observe_unit h' (a • A)
    rwa [map_smul,smul_eq_mul,abs_mul,he',abs_of_nonneg (nuclear_nonneg _)] at h0

lemma nuclear_eq_zero {A : Sym E} : nuclear A = 0 ↔ A = 0 := by
  refine ⟨fun h => ?_,fun he => ?_⟩
  · have hz (i) : value A i = 0 := abs_eq_zero.mp
      ((Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => abs_nonneg _) |>.mp h) i (Finset.mem_univ i))
    rw [← spectral A]
    simp [diagonal,hz]
  · obtain ⟨Q,_,hq⟩ := nuclear_attained A
    rw [← hq,he,map_zero]

lemma norm_le_nuclear (A : Sym E) : ‖A‖ ≤ nuclear A := by
  change ‖(A : Op E)‖ ≤ _
  conv_lhs => rw [← spectral A]
  exact diagonal_norm (nuclear_nonneg _) fun i =>
    Finset.single_le_sum (f := fun j => |value A j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)

lemma nuclear_le_norm (A : Sym E) : nuclear A ≤ finrank ℝ E * ‖A‖ := by
  calc
    nuclear A ≤ ∑ _ : Fin (finrank ℝ E), ‖A‖ := by
      refine Finset.sum_le_sum fun i _ => ?_
      rw [← axis_quad]
      simpa [(axis A).norm_eq_one] using quad_norm (A : Op E) (axis A i)
    _ = _ := by simp

lemma nuclear_sub (A B : Sym E) : nuclear A - nuclear B ≤ nuclear (A-B) := by
  have := nuclear_add (A-B) B
  rwa [sub_add_cancel,← sub_le_iff_le_add] at this

lemma nuclear_neg (A : Sym E) : nuclear (-A) = nuclear A := by
  have h := nuclear_scale (-1) A
  have he : (-1 : ℝ) • A = -A := by exact neg_one_smul ℝ A
  rwa [he,abs_neg,abs_one,one_mul] at h

theorem nuclear_continuous : Continuous (nuclear (E := E)) := by
  apply LipschitzWith.continuous (K := (finrank ℝ E : NNReal))
  apply lipschitzWith_iff_dist_le_mul.mpr
  intro A B
  rw [Real.dist_eq,dist_eq_norm,NNReal.coe_natCast]
  refine le_trans (abs_le.mpr ⟨?_,nuclear_sub _ _⟩) (nuclear_le_norm _)
  rw [neg_le,neg_sub,← nuclear_neg (A-B),neg_sub]
  exact nuclear_sub B A

end

end StructureCompetition.MomentComparison
