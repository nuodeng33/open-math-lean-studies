module

public import PairPrefix.Head

/-! PAIR-CHARTS. The original monic quartic and octic may be replaced by canonical representatives modulo old rows. -/
@[expose] public section
namespace MultiplicationBudget.PairPrefix
open Filter Topology Set ABCCommon Polynomial
noncomputable section

variable {p : Base} {P G D F H₀ L₀ f g h v : ℝ[X]} {A W Y : Space ℝ}
  {m n k : ℕ} {b c d e : ℝ}

lemma E_zero : E₂ 0 = E := by
  simp [E₂,E,E₁,curved]

lemma E_cubic (hf : F ∈ E) : F.coeff 3 = 0 := by
  obtain ⟨s,hs,a,rfl⟩ := splitRow hf
  have hm := coeff_eq_zero_of_natDegree_lt ((cap_one _ hs).trans_lt (by decide : 2 < 3))
  simp [smul_eq_C_mul,hm,coeff_X_pow]

lemma quartic_form (hg : Head 4 g) :
    g = quart (g.coeff 2) (g.coeff 1) + C (g.coeff 0) := by
  have hc : g.coeff 3 = 0 := hg.center
  ext i
  by_cases h : i ≤ 4
  · interval_cases i <;> norm_num [quart,coeff_X_pow,coeff_X,hc,hg.top]
  have hx := coeff_eq_zero_of_natDegree_lt (hg.degree.trans_lt (by omega : 4 < i))
  simp [hx,quart,coeff_X_pow,coeff_X,coeff_C,show i ≠ 0 by omega,show i ≠ 1 by omega,
    show i ≠ 2 by omega,show i ≠ 4 by omega]

def data (F : ℝ[X]) (d e w x y : ℝ) : Base :=
  ![d,e,F.coeff 6-2*d,F.coeff 5-2*e,residue F d e,w,x,y]

lemma canonical_eight (hf : Head 8 F) (d e w x y : ℝ) :
    F-H (data F d e w x y) ∈ E := by
  have hz : F.coeff 7 = 0 := hf.center
  apply low_rows ((natDegree_sub_le ..).trans (max_le hf.degree.le (H_degree _).le))
  · rw [coeff_sub,hf.top,top_eight (H_monic _) (H_degree _),sub_self]
  · rw [coeff_sub,hz,H_seventh,sub_zero]
  all_goals
    simp only [H_expansion,octTail,coeff_sub,coeff_add,coeff_C_mul,coeff_X_pow]
    norm_num [data,residue]
  ring

lemma U_eq (h : Tower A 0 H₀) (hf : f ∈ A) (mf : Head 8 f) (d e w x y : ℝ) :
    U (data f d e w x y) = A := by
  have ha : A = addRow E H₀ := h.eq.trans (by rw [E_zero])
  have hh : f - H₀ ∈ E :=
    high_rep grow_E.cap (ha ▸ hf : f ∈ addRow E H₀)
      (by rw [mf.degree];decide) mf.monic h.monic
  rw [U,←sameRow (canonical_eight mf d e w x y),sameRow hh,ha]

end
end MultiplicationBudget.PairPrefix
