module

public import PairC.Square
public import PairC.Compact

/-! PAIR-CHARTS. Polynomial relations that survive bounded limits of the first two square parameters. -/
@[expose] public section
namespace MultiplicationBudget.PairC
open Filter Topology Set ABCCommon
noncomputable section

variable {p p₀ : Base} {K N M : Six} {x : Four} {a B c f u v h w j b r s t : ℝ}

def lift₁ (p : Base) (K : Six) (a B : ℝ) := K 3 + p 2*B^2 - 2*a*B*p 5
def lift₂ (p : Base) (K : Six) (a B : ℝ) := K 4 + p 3*B^2 - 2*a*B*p 6
def lift₃ (p : Base) (K : Six) (a B : ℝ) := K 5 + p 4*B^2 - 2*a*B*p 7

structure Incidence (p : Base) (K : Six) (a B : ℝ) : Prop where
  square : a^2 = K 0
  first : a*lift₁ p K a B = B*K 1
  second : a*lift₂ p K a B = B*K 2
  aa : K 1*K 2 = 2*a^2*lift₃ p K a B
  aB : K 1*lift₂ p K a B = 2*a*B*lift₃ p K a B
  Ba : lift₁ p K a B*K 2 = 2*a*B*lift₃ p K a B
  BB : lift₁ p K a B*lift₂ p K a B = 2*B^2*lift₃ p K a B

lemma lift_rows (p : Base) (x : Four) :
    lift₁ p (q p x) (x 0) (x 1) = 2*x 1*x 2 ∧
    lift₂ p (q p x) (x 0) (x 1) = 2*x 1*x 3 ∧
    lift₃ p (q p x) (x 0) (x 1) = 2*x 2*x 3 := by
  refine ⟨?_,?_,?_⟩ <;> simp [lift₁,lift₂,lift₃,q] <;> ring

lemma incidence (p : Base) (x : Four) : Incidence p (q p x) (x 0) (x 1) := by
  obtain ⟨h₁,h₂,h₃⟩ := lift_rows p x
  refine ⟨rfl,?_,?_,?_,?_,?_,?_⟩
  · rw [h₁];change _ = _ * (2*x 0*x 2);ring
  · rw [h₂];change _ = _ * (2*x 0*x 3);ring
  · rw [h₃];change 2*x 0*x 2 * (2*x 0*x 3) = _;ring
  · rw [h₂,h₃];change 2*x 0*x 2 * _ = _;ring
  · rw [h₁,h₃];change _ * (2*x 0*x 3) = _;ring
  rw [h₁,h₂,h₃];ring

lemma lift_square (ha : a^2 = K 0) (hc : 2*a*c = K 1) (hf : 2*a*f = K 2)
    (hb : 2*B*c = lift₁ p K a B) (hg : 2*B*f = lift₂ p K a B)
    (hr : 2*c*f = lift₃ p K a B) : Square p K := by
  unfold lift₁ at hb
  unfold lift₂ at hg
  unfold lift₃ at hr
  exact (square_rows ..).mpr ⟨a,B,c,f,ha,hc,hf,by linarith,by linarith,by linarith⟩

lemma Incidence.of_a (h : Incidence p K a B) (ha : a ≠ 0) : Square p K := by
  apply lift_square (B := B) (c := K 1/(2*a)) (f := K 2/(2*a)) h.square
  · field_simp
  · field_simp
  · field_simp;exact h.first.symm
  · field_simp;exact h.second.symm
  field_simp
  linear_combination h.aa

lemma Incidence.of_B (h : Incidence p K a B) (hb : B ≠ 0) : Square p K := by
  apply lift_square (B := B) (c := lift₁ p K a B/(2*B)) (f := lift₂ p K a B/(2*B)) h.square
  · field_simp;exact h.first
  · field_simp;exact h.second
  · field_simp
  · field_simp
  field_simp
  linear_combination h.BB

lemma Incidence.test (h : Incidence p K a B) : Test p K := by
  by_cases ha : a = 0
  · by_cases hb : B = 0
    · subst a B
      obtain ⟨top,_,_,aa,ab,ba,bb⟩ := h
      simp [lift₁,lift₂] at top aa ab ba bb
      exact Or.inr (.inl ⟨top.symm,by tauto⟩)
    exact Or.inl (h.of_B hb)
  exact Or.inl (h.of_a ha)

end
end MultiplicationBudget.PairC
