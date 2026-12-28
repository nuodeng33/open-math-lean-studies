module

public import BBoxes.Common
public import ReflectionB.Main

/-! Returning the shared 35-slot dyadic chart to all 33 independent ordered coordinates. -/
@[expose] public section
namespace MultiplicationBudget.TenB
open OrderedB BBoxes Polynomial MatrixCertificates.Dyadic Cubic32
noncomputable section
set_option maxHeartbeats 1500000
set_option Elab.async false
set_option maxRecDepth 48000

def translate (z : Fin 33 → ℤ) (w : Slots ℝ) : Slots ℝ := fun i => scaled (z i)+w i

lemma plus_one (a : ℤ) : scaled (a + scale) = scaled a + 1 := by
  rw [scaled,scaled,Int.cast_add,add_div,div_self I.scale_pos.ne']

lemma by_slot {R : Type} [Add R] (v : Slots R) (zero one : R) (i : Fin 35) :
    coefficients v zero one i = if i=3 then v 1 + one else
      match slot i with | some j => v j | none => zero := by
  fin_cases i <;> rfl

lemma back (z : Fin 33 → ℤ) (w : Slots ℝ) :
    par (place z) w = coefficients (translate z w) 0 1 := by
  funext i
  have hslot (k : Fin 35) : (place z).slot k = slot k := rfl
  have hcenter (k : Fin 35) : (place z).center k = coefficients z 0 scale k := rfl
  rw [par,hslot,hcenter,by_slot,by_slot]
  by_cases hi : i = 3
  · subst i
    rw [ite_eq_left rfl,ite_eq_left rfl]
    change scaled (z 1+scale)+w 1 = scaled (z 1)+w 1+1
    rw [plus_one]
    ring
  rw [ite_eq_right hi,ite_eq_right hi]
  cases slot i
  · exact show scaled 0 = 0 by simp [scaled]
  rfl

lemma original (z : Fin 33 → ℤ) (w : Slots ℝ) :
    vec (raw (translate z w)) = chart (par (place z) w) := by
  rw [back,raw_wire]
  exact funext fun i => (chart_actual (coefficients (translate z w) 0 1) i).symm

lemma neighbor (z : Fin 33 → ℤ) (hz : Reaches z) {y : Slots ℝ} (hy : Near y) :
    ∃ a : Slots ℝ, vec (raw a) = y ∧ |a 2 - scaled (z 2)| ≤ scaled radius := by
  obtain ⟨w,hw,hv⟩ := hz y hy
  refine ⟨translate z w,?_,?_⟩
  · rw [original]
    funext j
    exact hv j
  rw [translate,add_sub_cancel_left,← Real.norm_eq_abs]
  exact (norm_le_pi_norm w 2).trans hw

end
end MultiplicationBudget.TenB
