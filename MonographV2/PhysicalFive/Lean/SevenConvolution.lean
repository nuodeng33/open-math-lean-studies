import SevenCubicTarget

/-! The three lower layers and the original 39-slot readout. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set
open Radial (arm target degreeAt trim convolution)
noncomputable section
set_option maxRecDepth 6500
set_option maxHeartbeats 3900000

theorem layer_0 (k n e : ℝ) (i : ℕ) (hb : 2 ≤ i) (he : i ≤ 10) :
    target (physicalFrame k n e) (sLayer k n) (qLayer k n) (i+12*0) = 0 := by
  interval_cases i <;>
    norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,
      Radial.rowH,Radial.rowT,qLayer,sLayer,physicalFrame]

theorem layer_1 (k n e : ℝ) (i : ℕ) (hb : 1 ≤ i) (he : i ≤ 10) :
    target (physicalFrame k n e) (sLayer k n) (qLayer k n) (i+12*1) = 0 := by
  interval_cases i <;>
    norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,
      Radial.rowH,Radial.rowT,qLayer,sLayer,physicalFrame] <;> ring

theorem layer_2 (k n e : ℝ) (i : ℕ) (hb : 1 ≤ i) (he : i ≤ 10) :
    target (physicalFrame k n e) (sLayer k n) (qLayer k n) (i+12*2) = 0 := by
  interval_cases i <;>
    norm_num [target,convolution,Finset.sum_range_succ,trim,degreeAt,
      Radial.rowH,Radial.rowT,qLayer,sLayer,physicalFrame] <;> ring


theorem target_congr {f g F G : ℕ → ℝ} {j : ℕ} (u : Eleven)
    (hf : ∀ i ≤ j, f i = F i) (hg : ∀ i ≤ j, g i = G i) :
    target u f g j = target u F G j := by
  unfold target convolution
  congr 1
  apply Finset.sum_congr rfl
  intro i hi
  have le : i ≤ j := Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
  unfold trim
  rw [hf i le,hg _ (Nat.sub_le j i)]

theorem lower_target (y : ℝ) (n : ℕ) (h : n < 36) :
    target (frame y) (sextic y) (quintic y) n =
      target (frame y) (sLayer (cubeScale y) (secondScale y)) (qLayer (cubeScale y) (secondScale y)) n :=
  target_congr _ (fun _ hi => ite_eq_left (hi.trans_lt h)) (fun _ hi => ite_eq_left (hi.trans_lt h))

theorem readback_39 (y : ℝ) (z : Marks45.Chart) (hz : z.1 = frame y)
    (hF : ∀ n < 48, Radial.hi z n = sextic y n)
    (hG : ∀ n < 48, Radial.lo z n = quintic y n) :
    model 0 z = nil (cubicTarget y) := by
  funext a
  obtain ⟨l,b,n⟩ := slot_bounds a
  rw [Radial.packed_model,Radial.target_eq,hz]
  have le : Radial.address (slot a) < 48 := by unfold Radial.address; omega
  rw [target_congr _ (fun i hi => hF i (hi.trans_lt le)) (fun i hi => hG i (hi.trans_lt le))]
  unfold Radial.address nil
  by_cases s : slot a % 4 = 3
  · rw [dite_eq_left (show slot a % 4 = 3 ∧ slot a/4 < 10 from ⟨s,by omega⟩)]
    exact congrArg (target (frame y) (sextic y) (quintic y)) (by change _ = slot a/4+12*3; rw [s])
  rw [dite_eq_right (fun h => s h.1),lower_target _ _ (by omega)]
  have hs : slot a % 4 = 0 ∨ slot a % 4 = 1 ∨ slot a % 4 = 2 := by omega
  rcases hs with h | h | h
  · rw [h]
    exact layer_0 _ _ _ _ (by omega) (by omega)
  · rw [h]
    exact layer_1 _ _ _ _ (by omega) (by omega)
  rw [h]
  exact layer_2 _ _ _ _ (by omega) (by omega)

#print axioms layer_0
#print axioms layer_1
#print axioms layer_2
#print axioms readback_39
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
