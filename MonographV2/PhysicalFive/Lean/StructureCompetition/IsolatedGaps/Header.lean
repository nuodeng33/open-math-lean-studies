module

public import StructureCompetition.IsolatedGaps.Pivots

/-! A normalized exact target has a free tail and retains its fifth row. -/
@[expose] public section
namespace StructureCompetition.IsolatedGaps
open PencilSelection Polynomial Submodule Module
open scoped Polynomial
noncomputable section

def header (l : Level) (z β : ℝ) : ℝ[X] :=
  X^l.degree + C z * X^(l.degree-2) + C β * X^(l.degree-3)

def tail (l : Level) (Y : ℝ[X]) (z β : ℝ) := Y - header l z β

variable {l : Level} {Y b : ℝ[X]} {z β g : ℝ}

theorem header_rows (l : Level) (z β : ℝ) :
    Head l (header l z β) z β 0 := by
  have hh := l.degree_pos
  refine ⟨⟨aligned_iff.mpr ⟨?_,?_⟩,?_⟩,?_,?_,?_⟩
  · change (header l z β).natDegree ≤ l.degree
    rw [natDegree_le_iff_coeff_eq_zero]
    intro n hn
    simp only [header,coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> first | omega | ring
  · change (header l z β).coeff (l.degree-1) = _
    rw [mul_zero,zero_mul]
    simp only [header,coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> first | omega | ring
  · change (header l z β).coeff l.degree = 1
    simp only [header,coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> first | omega | ring
  all_goals
    simp only [header,coeff_add,coeff_C_mul,coeff_X_pow]
    split_ifs <;> first | omega | ring

theorem Head.degree (h : Head l Y z β g) : Y.natDegree = l.degree := h.1.degree
theorem Head.top (h : Head l Y z β g) : Y.coeff l.degree = 1 := h.1.2
theorem Head.center (h : Head l Y z β g) : Y.coeff (l.degree-1) = 0 := h.1.next

lemma Head.tail_degree (h : Head l Y z β g) : (tail l Y z β).natDegree ≤ l.degree-4 := by
  have ha := header_rows l z β
  have hh := l.degree_pos
  rw [natDegree_le_iff_coeff_eq_zero]
  intro i hi
  rw [tail,coeff_sub]
  rcases (show l.degree < i ∨ i = l.degree ∨ i = l.degree-1 ∨ i = l.degree-2 ∨
      i = l.degree-3 by omega) with ht|rfl|rfl|rfl|rfl
  · rw [coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt ht),
      coeff_eq_zero_of_natDegree_lt (ha.degree.trans_lt ht),sub_self]
  · rw [h.top,ha.top,sub_self]
  · rw [h.center,ha.center,sub_self]
  · rw [h.2.1,ha.2.1,sub_self]
  rw [h.2.2.1,ha.2.2.1,sub_self]

lemma Head.tail_fifth (h : Head l Y z β g) : (tail l Y z β).coeff (l.degree-5) = g := by
  rw [tail,coeff_sub,h.2.2.2,(header_rows l z β).2.2.2,sub_zero]

theorem head_add (l : Level) (z β : ℝ) (hb : b.natDegree ≤ l.degree-4) :
    Head l (header l z β + b) z β (b.coeff (l.degree-5)) := by
  have h := header_rows l z β
  have hh := l.degree_pos
  have he : b ∈ alignedRows l.height 0 := by
    rw [aligned_iff,mul_zero,zero_mul]
    change b.natDegree ≤ l.degree ∧ b.coeff (l.degree-1) = 0
    exact ⟨by omega,coeff_eq_zero_of_natDegree_lt (by omega)⟩
  refine ⟨⟨(alignedRows l.height 0).add_mem h.1.1 he,?_⟩,?_,?_,?_⟩
  · change (header l z β + b).coeff l.degree = 1
    rw [coeff_add,h.top,coeff_eq_zero_of_natDegree_lt (show b.natDegree < l.degree by omega),add_zero]
  · rw [coeff_add,h.2.1,coeff_eq_zero_of_natDegree_lt
      (show b.natDegree < l.degree-2 by omega),add_zero]
  · rw [coeff_add,h.2.2.1,coeff_eq_zero_of_natDegree_lt
      (show b.natDegree < l.degree-3 by omega),add_zero]
  rw [coeff_add,h.2.2.2,zero_add]

end

end StructureCompetition.IsolatedGaps
