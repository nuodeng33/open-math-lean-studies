module

public import StructureCompetition.IsolatedGaps.Input

/-! Every centered miss needs two different nonzero active rows and a bounded second drop after scaling. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def ActiveRow (l : Level) (i : ℕ) := i < l.degree ∧ i ∉ baseRows

lemma exposed_row {l : Level} {i : ℕ} (h : i < l.degree) (hh : 4 < i) :
    ActiveRow l i := by
  refine ⟨h,?_⟩
  simp only [baseRows,Finset.mem_insert,Finset.mem_singleton]
  omega

lemma arbitrary_head {l : Level} {Y : ℝ[X]} (h : MonicBlock l.height Y) :
    Head l Y (Y.coeff (l.degree-2)) (Y.coeff (l.degree-3)) (Y.coeff (l.degree-5)) :=
  ⟨h,rfl,rfl,rfl⟩

variable {l : Level} {Y : ℝ[X]} {z β g c : ℝ}

lemma normalize_head (h : Head l Y z β g) (hb : β ≠ 0) :
    Head l (dilate l.degree (root3 β) Y) (z/root3 β ^ 2) 1 (g/root3 β ^ 5) := by
  have hh := l.degree_pos
  have ha := root3_ne hb
  refine ⟨dilate_block (l := l) h.1 ha,?_,?_,?_⟩
  · rw [dilate_row _ ha _ (by omega),h.2.1]
  · rw [dilate_row _ ha _ (by omega),h.2.2.1,cube_root3,div_self hb]
  rw [dilate_row _ ha _ (by omega),h.2.2.2]

theorem normalized_miss (h : Head l Y z β g) (hm : ¬Full l c Y) :
    β ≠ 0 ∧ Miss l c (dilate l.degree (root3 β) Y) := by
  have hb : β ≠ 0 := fun he => hm (zero_full h.degree ((fixed_third h).trans he) _)
  refine ⟨hb,(image_test (normalize_head h hb) c).mp ?_⟩
  intro hh
  exact hm ((hh.full (normalize_head h hb).degree).change (related_dilate _ (root3_ne hb) Y).symm)

theorem scaled_miss (h : Head l Y z β g) (hm : ¬Full l c Y) :
    2*root3 β ^ 2 < z ∧ z < 4*root3 β ^ 2 := by
  obtain ⟨hb,hg⟩ := normalized_miss h hm
  have ht := sq_pos_of_ne_zero (root3_ne hb)
  obtain ⟨hu,hv,_⟩ := miss_bounds (normalize_head h hb) hg
  exact ⟨(lt_div_iff₀ ht).mp hu,(div_lt_iff₀ ht).mp hv⟩

theorem axis_full (h : MonicBlock l.height Y)
    (ha : ∀ i j, ActiveRow l i → ActiveRow l j → Y.coeff i ≠ 0 → Y.coeff j ≠ 0 → i=j)
    (c : ℝ) : Full l c Y := by
  by_contra hm
  have hh := l.degree_pos
  have hy := arbitrary_head (l := l) h
  have hz : 0 < Y.coeff (l.degree-2) :=
    lt_of_le_of_lt (by positivity) (scaled_miss hy hm).1
  have he := ha _ _ (exposed_row (l := l) (i := l.degree-2) (by omega) (by omega))
    (exposed_row (l := l) (i := l.degree-3) (by omega) (by omega)) hz.ne'
      (normalized_miss hy hm).1
  omega

end

end StructureCompetition.IsolatedGaps
