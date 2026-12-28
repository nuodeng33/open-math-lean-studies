module

public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic.FinCases
public import Mathlib.Tactic.NormNum
public import Mathlib.Data.Fin.VecNotation
public import Mathlib.Tactic.Linarith

/-! SEVEN-MARK-MAX §2. The same seven disjoint open intervals isolate positions for both rational examples. -/
@[expose] public section
namespace StructureCompetition.SevenMarks.Example
noncomputable section

def p (x : ℝ) := x^2 + 4/5*(x+1)
def A (x : ℝ) := x^2 + 2*x
def change (b : Bool) : ℝ := if b then 1/10^14 else 0
def C₀ (b : Bool) (x : ℝ) := -55*p x/36 - change b*(231458+11285*x)
def E₀ (b : Bool) (x : ℝ) := -73*p x/36 + change b*(2335+251471*x)
def Δ (b : Bool) (x : ℝ) := 4*(A x)^2/3 - p x*E₀ b x
def R (b : Bool) (x : ℝ) := (p x*C₀ b x+Δ b x)^2 - (A x)^2*Δ b x

def cut : Fin 8 → ℝ := ![-7,-2,-11/10,-3/5,-33/100,0,1/2,1]

theorem cuts : StrictMono cut := by
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  fin_cases i <;> norm_num [cut,Fin.succ,Fin.castSucc]

theorem pos (x : ℝ) : 0 < p x := by
  unfold p
  nlinarith [sq_nonneg (x+2/5)]

theorem continuous_R (b : Bool) : Continuous (R b) := by
  unfold R Δ C₀ E₀ A p
  fun_prop

set_option maxHeartbeats 2500000 in
theorem opposite (b : Bool) (i : Fin 7) :
    R b (cut i.castSucc) * R b (cut i.succ) < 0 := by
  cases b <;> fin_cases i <;>
    norm_num [cut,Fin.succ,Fin.castSucc,R,Δ,C₀,E₀,p,A,change]

theorem guard (b : Bool) (x : ℝ) (h : R b x = 0) : A x ≠ 0 := by
  have ha : x * (x+2) = A x := by unfold A;ring
  intro hz
  rw [hz] at ha
  rcases mul_eq_zero.mp ha with h0|h0
  · subst x
    cases b <;> norm_num [R,Δ,C₀,E₀,p,A,change] at h
  have : x = -2 := by linarith
  subst x
  cases b <;> norm_num [R,Δ,C₀,E₀,p,A,change] at h

theorem roots (b : Bool) : ∃ f : Fin 7 → ℝ, StrictMono f ∧ ∀ i, R b (f i) = 0 := by
  have one (i : Fin 7) : ∃ x ∈ Set.Ioo (cut i.castSucc) (cut i.succ), R b x = 0 := by
    have lt : cut i.castSucc < cut i.succ := cuts Fin.castSucc_lt_succ
    rcases mul_neg_iff.mp (opposite b i) with h|h
    · exact intermediate_value_Ioo' lt.le (continuous_R b).continuousOn
        (show (0:ℝ) ∈ Set.Ioo _ _ from ⟨h.2,h.1⟩)
    exact intermediate_value_Ioo lt.le (continuous_R b).continuousOn
      (show (0:ℝ) ∈ Set.Ioo _ _ from h)
  choose f hf he using one
  refine ⟨f,?_,he⟩
  rw [Fin.strictMono_iff_lt_succ]
  intro i
  exact (hf i.castSucc).2.trans (hf i.succ).1

end
end StructureCompetition.SevenMarks.Example
