module

public import ABCCommon.Cap

/-! Canonical monic representatives and the first two rows of a high pivot. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

lemma normalize_row (h : 0 < p.natDegree) : ∃ f : ℝ[X], ∃ c : ℝ,
    f.Monic ∧ f.natDegree = p.natDegree ∧ c ≠ 0 ∧ p = c • f := by
  have hp : p ≠ 0 := by rintro rfl; simp at h
  have hc := leadingCoeff_ne_zero.mpr hp
  refine ⟨p.leadingCoeff⁻¹ • p,p.leadingCoeff,?_,natDegree_smul _ (inv_ne_zero hc),
    hc,(smul_inv_smul₀ hc _).symm⟩
  rw [Monic.def,smul_eq_C_mul,leadingCoeff_mul,leadingCoeff_C,inv_mul_cancel₀ hc]

lemma normalize_operand (hp : p ∈ V) (h : 0 < p.natDegree) :
    ∃ f ∈ V, f.Monic ∧ f.natDegree = p.natDegree ∧ addRow W p = addRow W f := by
  obtain ⟨f,c,hm,hd,hc,eq⟩ := normalize_row h
  rw [eq] at hp
  refine ⟨f,?_,hm,hd,by rw [eq,scaleRow hc]⟩
  simpa [hc] using V.smul_mem c⁻¹ hp

lemma normalize_product (hf : f ∈ V) (hg : g ∈ V)
    (h₁ : 0 < f.natDegree) (h₂ : 0 < g.natDegree) :
    ∃ F ∈ V, ∃ G ∈ V, F.Monic ∧ G.Monic ∧ F.natDegree=f.natDegree ∧
      G.natDegree=g.natDegree ∧ addRow V (f*g) = addRow V (F*G) := by
  obtain ⟨F,c,mf,df,hc,ef⟩ := normalize_row h₁
  obtain ⟨G,d,mg,dg,hd,eg⟩ := normalize_row h₂
  rw [ef] at hf
  rw [eg] at hg
  refine ⟨F,?_,G,?_,mf,mg,df,dg,?_⟩
  · simpa [hc] using V.smul_mem c⁻¹ hf
  · simpa [hd] using V.smul_mem d⁻¹ hg
  rw [ef,eg,smul_mul_assoc,mul_smul_comm,scaleRow hc,scaleRow hd]

lemma high_rep (cap : Cap V m) (hp : p ∈ addRow V q) (big : m < p.natDegree)
    (hm : p.Monic) (hn : q.Monic) : p-q ∈ V := by
  have hd := full_deg cap hp big
  obtain ⟨w,hw,c,e⟩ := splitRow hp
  have hc := hm.coeff_natDegree
  have hh := hn.coeff_natDegree
  rw [hd] at hh
  conv_lhs at hc => arg 1;rw [e]
  rw [coeff_add,coeff_eq_zero_of_natDegree_lt ((cap _ hw).trans_lt big),
    smul_eq_C_mul,coeff_C_mul,hh,mul_one,zero_add] at hc
  rw [e,hc,one_smul,add_sub_cancel_right]
  exact hw

lemma high_prev (cap : Cap V m) (hp : p ∈ addRow V q) (big : m+1 < p.natDegree)
    (hm : p.Monic) (hn : q.Monic) : p.nextCoeff = q.nextCoeff := by
  have hd := full_deg cap hp (by omega)
  have h := cap _ (high_rep cap hp (by omega) hm hn)
  rw [nextCoeff_of_natDegree_pos (by omega : 0 < p.natDegree),
    nextCoeff_of_natDegree_pos (by omega : 0 < q.natDegree),hd]
  exact sub_eq_zero.mp ((coeff_sub ..).symm.trans (coeff_eq_zero_of_natDegree_lt (by omega :
    (p-q).natDegree < p.natDegree-1)))

end
end MultiplicationBudget.ABCCommon
