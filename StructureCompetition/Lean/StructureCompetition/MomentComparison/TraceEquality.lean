module

public import StructureCompetition.MomentComparison.Conditioning

/-! Equality in the PSD trace estimate puts the entire range in the bottom eigenspace. -/
@[expose] public section
namespace StructureCompetition.MomentComparison
open Filter Topology Metric Module
open scoped RealInnerProductSpace
noncomputable section

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

variable [FiniteDimensional ℝ E]
variable {Z : Sym E} {Q : Op E} {a : ℝ}

lemma PSD.equality_axes (hz : PSD Z) (h : ∀ x, a * ‖x‖^2 ≤ quad Q x)
    (he : a * tr Z = observe Q Z) (i : Fin (finrank ℝ E)) (hi : value Z i ≠ 0) :
    a = quad Q (axis Z i) := by
  have h1 (j) : a ≤ quad Q (axis Z j) := by
    simpa [(axis Z).norm_eq_one] using h (axis Z j)
  rw [tr_spectral,Finset.mul_sum,observe_spectral] at he
  have ht := (Finset.sum_eq_sum_iff_of_le (s := Finset.univ)
    (f := fun j => a * value Z j) (g := fun j => value Z j * quad Q (axis Z j))
    (fun j _ => by rw [mul_comm a]; exact mul_le_mul_of_nonneg_left (h1 j) (PSD.iff.mp hz j))).mp
    he i (Finset.mem_univ i)
  rw [mul_comm a] at ht
  exact mul_left_cancel₀ hi ht

theorem PSD.range_eigen (hz : PSD Z) (hs : IsSelfAdjoint Q)
    (h : ∀ x, a * ‖x‖^2 ≤ quad Q x) (he : a * tr Z = observe Q Z) (x : E) :
    Q ((Z : Op E) x) = a • (Z : Op E) x := by
  rw [← spectral Z,diagonal_apply,map_sum,Finset.smul_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  by_cases hi : value Z i = 0
  · simp [hi]
  have heig : Q (axis Z i) = a • axis Z i :=
    lower_eigen hs h (by rw [← hz.equality_axes h he i hi,(axis Z).norm_eq_one]; ring)
  rw [map_smul,map_smul,heig,smul_comm a (value Z i),smul_comm a ⟪axis Z i,x⟫]

theorem PSD.least_of_equality (hz : PSD Z) (ht : 0 < tr Z)
    (h : ∀ x, a * ‖x‖^2 ≤ quad Q x) (he : a * tr Z = observe Q Z) :
    least Q = a := by
  rw [tr_spectral] at ht
  obtain ⟨i,_,hi⟩ := Finset.exists_ne_zero_of_sum_ne_zero ht.ne'
  have hn := (axis Z).norm_eq_one i
  refine le_antisymm ((least_le Q hn).trans_eq (hz.equality_axes h he i hi).symm) ?_
  have nz : axis Z i ≠ 0 := norm_ne_zero_iff.mp (hn.trans_ne one_ne_zero)
  let : Nontrivial E := ⟨axis Z i,0,nz⟩
  obtain ⟨y,hy,hey⟩ := least_attained Q
  rw [← hey]
  simpa [hy] using h y

lemma zero_images {K : Cone E} (h : PositiveOn K Q) {n : ℕ} {u : Fin n → E} {w : Fin n → ℝ}
    (hu : ∀ i, u i ∈ K.carrier) (hw : ∀ i, 0 ≤ w i)
    (he : observe Q (∑ i, w i • atom (u i)) = 0) (i : Fin n) (hi : w i ≠ 0) :
    quad Q (u i) = 0 := by
  simp only [map_sum,map_smul,smul_eq_mul,observe_atom] at he
  exact (mul_eq_zero.mp ((Finset.sum_eq_zero_iff_of_nonneg
    (fun j _ => mul_nonneg (hw j) (h _ (hu j)))).mp he i (Finset.mem_univ _))).resolve_left hi

end

end StructureCompetition.MomentComparison
