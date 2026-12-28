module

public import PairC.Incidence

/-! PAIR-CHARTS. When the leading coefficient is positive the exact square test reduces to three quadratics in one real number. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

def PositiveRoot (p : Base) (K : Six) (z : ℝ) : Prop :=
  z*K 1 - p 2*K 0*z^2 + 2*K 0*z*p 5 = K 3 ∧
  z*K 2 - p 3*K 0*z^2 + 2*K 0*z*p 6 = K 4 ∧
  K 1*K 2 = 2*K 0*(K 5+p 4*K 0*z^2-2*K 0*z*p 7)

variable {p : Base} {K : Six} {a B t : ℝ}

lemma PositiveRoot.of_square (hk : 0 < K 0) (hs : Square p K) :
    ∃ z, PositiveRoot p K z := by
  obtain ⟨a,B,c,f,ha,hc,hf,hb,hg,hd⟩ := (square_rows ..).mp hs
  have hn : a ≠ 0 := by rintro he;rw [he] at ha;nlinarith
  refine ⟨B/a,?_⟩
  rw [PositiveRoot,←ha,←hc,←hf,←hb,←hg,←hd]
  refine ⟨?_,?_,?_⟩ <;> field_simp
  ring

lemma PositiveRoot.to_square (hk : 0 < K 0) {z : ℝ} (h : PositiveRoot p K z) :
    Square p K := by
  let a := Real.sqrt (K 0)
  have ha : a^2 = K 0 := Real.sq_sqrt hk.le
  have hn : a ≠ 0 := (Real.sqrt_pos.mpr hk).ne'
  obtain ⟨hb,hg,hd⟩ := h
  rw [← ha] at hb hg hd
  refine (square_rows ..).mpr ⟨a,a*z,K 1/(2*a),K 2/(2*a),ha,?_,?_,?_,?_,?_⟩
  · field_simp
  · field_simp
  · field_simp;linear_combination hb
  · field_simp;linear_combination hg
  field_simp;linear_combination hd

end
end MultiplicationBudget.PairC
