module

public import StructureCompetition.IsolatedGaps.RootBound

/-! For a line with any active variation the same two tails are covered for every center. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def lineAt (P Q : ℝ[X]) (t : ℝ) := P + C t*Q

lemma line_coeff (P Q : ℝ[X]) (t : ℝ) (i : ℕ) :
    (lineAt P Q t).coeff i = P.coeff i+t*Q.coeff i := by
  rw [lineAt,coeff_add,coeff_C_mul]

theorem line_ends (l : Level) (P Q : ℝ[X]) (h : ∀ t, MonicBlock l.height (lineAt P Q t))
    (ha : ∃ i, ActiveRow l i ∧ Q.coeff i ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ |t| → ∀ c, Full l c (lineAt P Q t) := by
  obtain ⟨i,hi,hq⟩ := ha
  obtain ⟨K,hK,hb⟩ := raw_active l
  obtain ⟨B,hB,hu⟩ := line_root_bound (P.coeff (l.degree-2)) (Q.coeff (l.degree-2))
    (P.coeff (l.degree-3)) (Q.coeff (l.degree-3))
  let A := K*B^(l.degree-i)
  refine ⟨(A+|P.coeff i|)/|Q.coeff i|+1,by unfold A;positivity,?_⟩
  intro t ht c
  by_contra hm
  have hy := arbitrary_head (l := l) (h t)
  have hs := scaled_miss hy hm
  have hr := hb _ _ _ _ _ hy hm i hi
  simp only [line_coeff] at hs hr
  have hv := hu t hs.1 hs.2
  have he : |P.coeff i+t*Q.coeff i| ≤ A :=
    hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hv _) hK.le)
  linarith only [parameter_bound hq he,ht]

theorem axis_covered (l : Level) (Y : ℝ[X]) (h : MonicBlock l.height Y)
    (ha : ∀ i j, ActiveRow l i → ActiveRow l j → Y.coeff i ≠ 0 → Y.coeff j ≠ 0 → i=j)
    (c : ℝ) : coordinates (l.degree+1) Y ∈ augmented l c :=
  total_subset l c (Or.inl (axis_full (l := l) h ha c).mem)

theorem line_covered (l : Level) (P Q : ℝ[X]) (h : ∀ t, MonicBlock l.height (lineAt P Q t))
    (ha : ∃ i, ActiveRow l i ∧ Q.coeff i ≠ 0) :
    ∃ T : ℝ, 0 < T ∧ ∀ t, T ≤ |t| → ∀ c,
      coordinates (l.degree+1) (lineAt P Q t) ∈ augmented l c := by
  obtain ⟨T,hT,ht⟩ := line_ends l P Q h ha
  exact ⟨T,hT,fun t h c => total_subset l c (Or.inl (ht t h c).mem)⟩

end

end StructureCompetition.IsolatedGaps
