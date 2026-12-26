module

public import MeanPair.Five

/-! MEAN-PAIR. Exact leading rows of the reduced octic times a quartic, and the prescribed fourth product. -/
@[expose] public section
namespace MultiplicationBudget.MeanPair
open Polynomial ABCCommon
noncomputable section

variable {m n k i : ℕ} {M D S T L A U V p q : ℝ[X]}

variable {a b d e u v w z μ : ℝ} {H Y r f g P Q : ℝ[X]}

def Fourth (H D : ℝ[X]) : Prop :=
  ∃ f ∈ addRow E H, ∃ g ∈ E, f.natDegree = 8 ∧ g.natDegree = 4 ∧
      f*g-D ∈ addRow E H

lemma Fourth.grow (h : Fourth H D) (hh : Centered 8 H) :
    Grow 4 (addRow (addRow E H) D) := by
  obtain ⟨f,hf,g,hg,_,_,hfg⟩ := h
  rw [←sameRow hfg]
  exact (three hh.toTop.monic hh.toTop.degree hh.center).step hf (oldRow hg)

lemma fourth_correct (hh : Centered 8 H) (hr : residue H d e ≠ 0)
    (hy : (H*quart d e-D).natDegree ≤ 8) (h₇ : (H*quart d e-D).coeff 7 = 0) :
    Fourth H D := by
  obtain ⟨f,hf,low⟩ := lower_solve hh.toTop.monic hh.toTop.degree hh.center hr hy h₇
  have hb : f.natDegree ≤ 4 := grow_E.cap _ hf
  refine ⟨H-f,(addRow E H).sub_mem (newRow _ _) (oldRow hf),quart d e,quartE d e,?_,
      (quart_center d e).toTop.degree,?_⟩
  · rw [natDegree_sub_eq_left_of_natDegree_lt
      (hb.trans_lt ((by decide : 4 < 8).trans_eq hh.toTop.degree.symm)),hh.toTop.degree]
  rw [sub_mul,sub_right_comm]
  exact low

lemma stem_rows (u v w d e : ℝ) :
    (stem u v w * quart d e).coeff 10 = u+d ∧
    (stem u v w * quart d e).coeff 9 = v+e ∧
    (stem u v w * quart d e).coeff 7 = w+u*e+v*d := by
  rw [mul_quart]
  simp only [coeff_add,coeff_C_mul,coeff_mul_X_pow']
  norm_num [stem,coeff_X_pow]
  ring

lemma stem_fourth (hd : Centered 12 D) (hr : residue (stem u v w) d e ≠ 0)
    (hs : D.coeff 10 = u+d) (ht : D.coeff 9 = v+e) (hk : D.coeff 7 = w+u*e+v*d) :
    Fourth (stem u v w) D := by
  obtain ⟨a,b,c⟩ := stem_rows u v w d e
  have hm := high_diff (mul_high (stem_center u v w) d e) hd
  obtain ⟨le,h₇⟩ := three_high hm (by rw [coeff_sub,a,hs,sub_self])
    (by rw [coeff_sub,b,ht,sub_self]) (by rw [coeff_sub,c,hk,sub_self])
  exact fourth_correct (stem_center u v w) hr le h₇

end
end MultiplicationBudget.MeanPair
