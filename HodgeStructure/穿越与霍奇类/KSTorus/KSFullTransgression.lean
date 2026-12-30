import KSFullOriginal

namespace KSTorus
open KSClifford KSFull KSEnergy
open scoped Matrix
noncomputable section

def homologous (q r : T C → Tensor ℝ C) :=
  ∃ w : (C → ℝ) → Flat C 3, ContDiff ℝ 1 w ∧ periodic w ∧
    ∀ x v, extDeriv w x v =
      read₄ (q (proj x)) (v 0) (v 1) (v 2) (v 3) -
      read₄ (r (proj x)) (v 0) (v 1) (v 2) (v 3)

theorem changeConnection {q r : T C → Tensor ℝ C} {s : ℝ} (h : represents q s)
    (c : ∀ i j k l, Continuous (fun t => r t i j k l)) (e : homologous r q) :
    represents r s := by
  obtain ⟨_,w,hw,hp,b⟩ := h
  obtain ⟨a,ha,hz,y⟩ := e
  refine ⟨c,a+w,ha.add hw,?_,?_⟩
  · intro x v
    rw [Pi.add_apply,hz x v,hp x v,Pi.add_apply]
  intro x v
  rw [extDeriv_add (ha.differentiable (by decide) x)
    (hw.differentiable (by decide) x),add_apply,y,b]
  ring

end
end KSTorus
