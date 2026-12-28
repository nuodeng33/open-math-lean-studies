module

public import PairB.Guard

/-! An explicit approximating family at each finite singular point, including two zero columns. -/
@[expose] public section
namespace MultiplicationBudget.PairB
open Polynomial ABCCommon Filter Topology Set
noncomputable section

variable {z : Data} {v w : Triple} {b B t : ℝ}

def moveX (z : Data) (w : Triple) (t : ℝ) : Data :=
  (Function.update z.1 7 (z.1 7+t*w 2),
    ![z.2.1 0+t*w 0,z.2.1 1+t*w 1,z.2.1 2,z.2.1 3],z.2.2)

lemma moveX_zero (z : Data) (w : Triple) : moveX z w 0 = z := by
  simp only [moveX,zero_mul,add_zero,Function.update_eq_self]
  refine Prod.ext rfl (Prod.ext ?_ rfl)
  funext i;fin_cases i <;> rfl

lemma cont_moveX (z : Data) (w : Triple) : Continuous (moveX z w) := by
  unfold moveX
  refine Continuous.prodMk ?_ (Continuous.prodMk ?_ continuous_const)
  · apply continuous_pi
    intro i
    by_cases h : i = 7 <;> simp [Function.update,h] <;> fun_prop
  apply continuous_pi
  intro i
  fin_cases i <;> simp <;> fun_prop

lemma moveX_scale (z : Data) (w : Triple) (b t : ℝ) :
    atScale (moveX z w t) b = atScale z b + t • w := by
  funext i
  fin_cases i <;> norm_num [moveX,atScale,Function.update] <;> ring

theorem finiteTrial.mem (h : finiteTrial z b) : z ∈ closure realized := by
  by_cases hz : x z = 0
  · let v := y z b
    let u := fun t : ℝ => adjust (moveX z v t) b v
    have hu : Continuous u := cont_adjust (cont_moveX _ _) continuous_const continuous_const
    have he : u 0 = z := by simp only [u,v,moveX_zero,adjust_id h.1]
    rw [← he]
    refine drop_exception u hu ?_ 0
    intro t ht
    apply exactTrial.mem (b := b) (B := t⁻¹)
    refine ⟨adjusted_linear ..,?_⟩
    dsimp only [u]
    rw [adjusted_y,adjusted_x,moveX_scale,h.1.base,hz,zero_add,inv_smul_smul₀ ht]
  obtain ⟨B,hB⟩ := h.2.factor hz
  exact exactTrial.mem (b := b) (B := B) ⟨h.1,hB⟩

end
end MultiplicationBudget.PairB
