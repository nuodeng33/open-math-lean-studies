module

public import PairC.Incidence

/-! PAIR-CHARTS. At a zero leading coefficient only the degenerate axis and one positive quadratic root remain. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

def residual (p : Base) (K : Six) (z : ℝ) :=
  (p 2*p 3-2*p 4)*z^2+(p 3*K 3+p 2*K 4-2*K 5)*z+K 3*K 4

def ZeroRoot (p : Base) (K : Six) : Prop :=
  K 1 = 0 ∧ K 2 = 0 ∧
  ((K 3 = 0 ∧ K 4 = 0) ∨ ∃ z : ℝ, 0 < z ∧ residual p K z = 0)

variable {p : Base} {K : Six} {a B t : ℝ}

lemma ZeroRoot.of_square (hk : K 0 = 0) (hs : Square p K) : ZeroRoot p K := by
  obtain ⟨a,B,c,f,ha,hc,hf,hb,hg,hd⟩ := (square_rows ..).mp hs
  have hz := sq_eq_zero_iff.mp (ha.trans hk)
  subst a
  refine ⟨by simpa using hc.symm,by simpa using hf.symm,?_⟩
  by_cases h : B = 0
  · subst B;exact .inl ⟨by simpa using hb.symm, by simpa using hg.symm⟩
  right
  refine ⟨B^2,sq_pos_of_ne_zero h,?_⟩
  rw [residual,←hb,←hg,←hd];ring

lemma ZeroRoot.to_square (hk : K 0 = 0) (h : ZeroRoot p K) : Square p K := by
  obtain ⟨hc,hf,⟨hb,hg⟩|⟨z,pos,hz⟩⟩ := h
  · refine (square_rows ..).mpr ⟨0,0,1,K 5/2,?_,?_,?_,?_,?_,?_⟩
    all_goals simp [hk,hc,hf,hb,hg]
    ring
  let B := Real.sqrt z
  have he : B^2 = z := Real.sq_sqrt pos.le
  have hn : B ≠ 0 := (Real.sqrt_pos.mpr pos).ne'
  rw [residual,←he] at hz
  refine (square_rows ..).mpr ⟨0,B,(K 3+p 2*B^2)/(2*B),(K 4+p 3*B^2)/(2*B),
    ?_,?_,?_,?_,?_,?_⟩
  · simp [hk]
  · simp [hc]
  · simp [hf]
  · field_simp;ring
  · field_simp;ring
  field_simp;linear_combination hz

end
end MultiplicationBudget.PairC
