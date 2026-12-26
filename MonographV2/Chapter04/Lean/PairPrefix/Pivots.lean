module

public import PairPrefix.Canonical

/-! PAIR-CHARTS. Degree, monicity and centering of the chosen representatives, with zero residue allowed. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma Head.coeff_zero (h : Head n f) (hl : n < k) : f.coeff k = 0 :=
  coeff_eq_zero_of_natDegree_lt (h.degree.trans_lt hl)

lemma Head.mul (hf : Head m f) (hg : Head n g) (hm : 0 < m) (hn : 0 < n) :
    Head (m+n) (f*g) := by
  apply head_of_tilt (hf.monic.mul hg.monic)
    (by rw [hf.monic.natDegree_mul hg.monic,hf.degree,hg.degree]) (by omega)
  rw [hf.monic.nextCoeff_mul hg.monic,hf.prev hm,hg.prev hn,add_zero]

lemma Head.add (hf : Head n f) (hg : g.natDegree+1 < n) : Head n (f+g) := by
  have hi : g.natDegree < f.natDegree := by rw [hf.degree];omega
  have he := natDegree_add_eq_left_of_natDegree_lt hi
  refine ⟨?_,he.trans hf.degree,?_⟩
  · rw [Monic.def,←coeff_natDegree,he,coeff_add,hf.monic.coeff_natDegree,
      coeff_eq_zero_of_natDegree_lt hi,add_zero]
  rw [coeff_add,hf.center,coeff_eq_zero_of_natDegree_lt (show g.natDegree < n-1 by omega),add_zero]

lemma Head.sub (hf : Head n f) (hg : g.natDegree+1 < n) : Head n (f-g) := by
  rw [sub_eq_add_neg]
  exact hf.add (by rwa [natDegree_neg])

lemma L_head (p : Base) : Head 4 (L p) := by
  have hx : Head 4 (X^4) := ⟨monic_X_pow _,natDegree_X_pow _,by norm_num [coeff_X_pow]⟩
  simp only [L,quart]
  have h₁ : (C (p 0)*X^2).natDegree ≤ 2 := by compute_degree!
  have h₂ : (C (p 1)*X).natDegree ≤ 1 := by compute_degree!
  exact (hx.add (by omega)).add (by omega)

lemma H_head (p : Base) : Head 8 (H p) :=
  ⟨H_monic p,H_degree p,H_seventh p⟩

lemma T_head (p : Base) : Head 12 (T p) :=
  ((H_head p).mul (L_head p) (by decide) (by decide)).sub (by have := omega_cap p;omega)

lemma cap_U (p : Base) : Cap (U p) 8 := (U_grow p).cap

lemma cap_V (p : Base) : Cap (V p) 12 := (cap_U p).add (n := 12) (T_head p).degree.le

end
end MultiplicationBudget.PairPrefix
