module

public import ABCCommon.Quartic

/-! At three products a degree above six forces both quartic inputs. The two next coefficients add. -/
@[expose] public section
namespace MultiplicationBudget.ABCCommon
open Polynomial
noncomputable section

variable {P Q D F G M N H T f g p q x y w : ℝ[X]} {n m j k : ℕ} {V W : Space ℝ}
  {a b c d e : ℝ}

structure Tower (V : Space ℝ) (b : ℝ) (H : ℝ[X]) : Prop where
  eq : V = addRow (E₂ b) H
  monic : H.Monic
  degree : H.natDegree = 8
  tilt : H.nextCoeff = 2*b

lemma Tower.cap (t : Tower V b H) : Cap V 8 := by
  rw [t.eq]
  exact (E₂_cap b).add (n := 8) t.degree.le

lemma Tower.low (t : Tower V b H) (hp : p ∈ V) (hd : p.natDegree < 8) : p ∈ E₂ b := by
  rw [t.eq] at hp
  exact cut (E₂_cap b) (by rw [t.degree];decide) hp (hd.trans_eq t.degree.symm)

lemma Tower.degrees (t : Tower V b H) (hp : p ∈ V) :
    p.natDegree ≤ 2 ∨ p.natDegree = 4 ∨ p.natDegree = 8 := by
  have := t.cap p hp
  by_cases h : p.natDegree < 8
  · exact (E₂_degree (t.low hp h)).imp_right Or.inl
  omega

lemma three_tower (run : Grow 3 V) (hp : p ∈ V) (hd : 6 < p.natDegree) :
    ∃ b H, Tower V b H := by
  cases run with
  | @step _ W f g before hf hg =>
    have cap : Cap W 4 := before.cap
    have hprod := full_deg cap hp (by omega)
    have add := deg_product (show 0 < (f*g).natDegree by omega)
    have := cap f hf
    have := cap g hg
    obtain ⟨b,ew⟩ : ∃ b, W = E₂ b := by
      rcases le_total g.natDegree f.natDegree with le|le
      · exact E₂_after before hf (by omega)
      exact E₂_after before hg (by omega)
    subst W
    have df := E₂_degree hf
    have dg := E₂_degree hg
    obtain ⟨F,hF,G,hG,mF,mG,dF,dG,eq⟩ := normalize_product hf hg (by omega) (by omega)
    refine ⟨b,F*G,eq,mF.mul mG,?_,?_⟩
    · rw [mF.natDegree_mul mG];omega
    rw [mF.nextCoeff_mul mG,E₂_prev hF mF (by omega),E₂_prev hG mG (by omega)]
    ring

theorem third_cases (run : Grow 3 V) :
    Cap V 6 ∨ ∃ b H, Tower V b H := by
  by_cases h : Cap V 6
  · exact .inl h
  unfold Cap at h
  push Not at h
  obtain ⟨p,hp,hd⟩ := h
  exact .inr (three_tower run hp hd)

end
end MultiplicationBudget.ABCCommon
