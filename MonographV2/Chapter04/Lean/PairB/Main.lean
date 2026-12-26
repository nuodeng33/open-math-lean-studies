module

public import PairB.Nonzero
public import PairB.Zero

/-! PAIR-CHARTS. The full real reciprocal converse and the independent B coordinates. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Filter Topology Set ABCCommon Polynomial
noncomputable section

def moveR (z : Data) (r : ℝ) : Data :=
  (z.1,Function.update z.2.1 2 r,z.2.2)

lemma cont_moveR (z : Data) : Continuous (moveR z) := by
  unfold moveR
  refine continuous_const.prodMk (Continuous.prodMk ?_ continuous_const)
  apply continuous_pi
  intro i
  by_cases h : i = 2 <;> simp [Function.update,h] <;> fun_prop

theorem infiniteTrial.mem {z : Data} (h : infiniteTrial z) : z ∈ closure realized := by
  obtain ⟨hh,hw,hp⟩ := h
  by_cases hv : atPole z.1 = 0
  · have hu := congrFun hv 0
    have hv' := congrFun hv 1
    have hi : moveR z (z.2.1 2) = z := by simp [moveR]
    rw [←hi]
    apply drop_exception (moveR z) (cont_moveR z)
    intro r hr
    exact zero_mem _ hh hw hu hv' (by simpa [moveR] using hr)
  obtain ⟨k,hk⟩ := hp.swap.factor hv
  exact nonzero_mem _ _ hh hw hk

theorem criterion_iff (z : Data) : z ∈ closure realized ↔ criterion z := by
  refine ⟨necessary,?_⟩
  rintro (⟨b,h⟩|h)
  · exact h.mem
  exact h.mem

theorem projective_iff (z : Data) :
    z ∈ closure realized ↔ ∃ u ∈ circle, test z u.1 u.2 :=
  (criterion_iff z).trans (circle_iff z)

end
end MultiplicationBudget.PairB
