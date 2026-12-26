module

public import PairBReal.Range

/-! PAIR-CHARTS. Three visible rows determine the discarded part of the twelve, without dividing by a residue. -/
@[expose] public section
namespace MultiplicationBudget.PairBReal
open Filter Topology Set ABCCommon Polynomial PairB PairPrefix
noncomputable section

variable {p : Base} {u v : Four} {y : Data}
  {f g G D : ℝ[X]} {a b c d e h j k : ℝ}

def row (g f : ℝ[X]) (i : ℕ) := f.coeff 8*g.coeff i-f.coeff i

lemma old_iff (hy : f.natDegree ≤ 8) (hs : f.coeff 7 = 0) :
    f ∈ U p ↔ row (H p) f 6 = 0 ∧ row (H p) f 5 = 0 ∧ row (H p) f 3 = 0 := by
  have eq (i : ℕ) :
      (f-C (f.coeff 8)*H p).coeff i = -row (H p) f i := by
    rw [coeff_sub,coeff_C_mul,row];ring
  constructor
  · intro h
    have hv : f-C (f.coeff 8)*H p ∈ E := by
      obtain ⟨v,hv,c,rfl⟩ := splitRow h
      have he : v.natDegree ≤ 4 := grow_E.cap _ hv
      rw [smul_eq_C_mul,coeff_add,coeff_C_mul,(H_head p).top,
        coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 4 < 8))]
      simpa using hv
    have hc : (f-C (f.coeff 8)*H p).natDegree ≤ 4 := grow_E.cap _ hv
    have h₆ := coeff_eq_zero_of_natDegree_lt (hc.trans_lt (by decide : 4 < 6))
    have h₅ := coeff_eq_zero_of_natDegree_lt (hc.trans_lt (by decide : 4 < 5))
    have h₃ := E_cubic hv
    simp only [eq,neg_eq_zero] at h₆ h₅ h₃
    exact ⟨h₆,h₅,h₃⟩
  rintro ⟨h₆,h₅,h₃⟩
  have hv : f-C (f.coeff 8)*H p ∈ E := by
    apply low_rows ((natDegree_sub_le ..).trans
      (max_le hy ((natDegree_C_mul_le ..).trans (H_head p).degree.le)))
    · rw [coeff_sub,coeff_C_mul,(H_head p).top,mul_one,sub_self]
    · rw [coeff_sub,coeff_C_mul,H_seventh,hs,mul_zero,sub_zero]
    · rw [eq,h₆,neg_zero]
    · rw [eq,h₅,neg_zero]
    rw [eq,h₃,neg_zero]
  simpa using (U p).add_mem (E_le_U p hv) (cMul (f.coeff 8) (H_mem p))

def small (D : ℝ[X]) (p : Base) := D-H p*L p

lemma old_row (D : ℝ[X]) (p : Base) (i : ℕ) :
    row (H p) (D-T p) i = row (H p) (small D p) i - (Ω p).coeff i := by
  have he := coeff_eq_zero_of_natDegree_lt ((omega_cap p).trans_lt (by decide : 6 < 8))
  simp only [row,T,small,coeff_sub,he]
  ring

lemma solve_iff (hy : (D-T p).natDegree ≤ 8) (hs : (D-T p).coeff 7 = 0) :
    D-T p ∈ U p ↔ row (H p) (small D p) 6 = p 5 ∧
      row (H p) (small D p) 5 = p 6 ∧
      row (H p) (small D p) 3 - p 1*p 5-p 0*p 6 = p 7 := by
  obtain ⟨h₁,h₂,h₃⟩ := omega_rows p
  rw [old_iff hy hs,old_row,old_row,old_row,h₁,h₂,h₃,sub_eq_zero,sub_eq_zero,sub_eq_zero]
  rw [sub_eq_iff_eq_add,sub_eq_iff_eq_add]
  ring_nf

end
end MultiplicationBudget.PairBReal
