import SevenArmUpper
import SevenArmJet

/-! At each of the three finite positions and at reciprocal zero, every
packed arm readout is on one affine line. The contact has its tangent. -/
namespace StructureCompetition.Physical45.CompensationRoots.SevenActual
open Marks45 Set Filter Topology
open Radial (arm degreeAt)
noncomputable section
set_option maxRecDepth 8200
set_option maxHeartbeats 1200000

def rowMark (y : ℝ) (i : ℕ) (v : ℝ) := arm (frame y) (mark y v) v i

def fittedRow (y : ℝ) (i : ℕ) (v : ℝ) := quintic y i + v*(sextic y i - quintic y i)

theorem guard_line {y : ℝ} (hy : y ∈ Ioo lo hi) (v : ℝ) :
    1-4*v*(-1-lineY y v) ≠ 0 := by
  have h := discriminant_all hy v
  have e : -1-lineY y v = -1-y+tangentSlope y*v := by unfold lineY; ring
  rw [e]
  exact h.ne'

theorem lower_equation {y : ℝ} (hy : y ∈ Ioo lo hi) (i : ℕ)
    (hi : i < 36) (hd : degreeAt i ≤ 24) (v : ℝ) :
    rowMark y i v = fittedRow y i v +
      correction (cubeScale y) (secondScale y) i (rowError y v) := by
  have h := guard_line hy v
  unfold rowMark fittedRow frame mark rowError
  rw [sextic,quintic,ite_eq_left hi,ite_eq_left hi]
  unfold degreeAt at hd
  have he : i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 ∨ i = 12 ∨ i = 13 ∨ i = 14 ∨ i = 15 ∨ i = 16 ∨ i = 17 ∨ i = 24 ∨ i = 25 ∨ i = 26 ∨ i = 27 ∨ i = 28 ∨ i = 29 := by omega
  rcases he with rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exact unpack_0 _ _ _ _ _ _
  · exact unpack_1 _ _ _ _ _ _
  · exact unpack_2 _ _ _ _ _ _
  · exact unpack_3 _ _ _ _ _ _
  · exact unpack_4 _ _ _ _ _ _
  · exact unpack_5 _ _ _ _ _ _
  · exact unpack_6 _ _ _ _ _ _
  · exact unpack_12 _ _ _ _ _ _
  · exact unpack_13 _ _ _ _ _ _ h
  · exact unpack_14 _ _ _ _ _ _ h
  · exact unpack_15 _ _ _ _ _ _ h
  · exact unpack_16 _ _ _ _ _ _
  · exact unpack_17 _ _ _ _ _ _
  · exact unpack_24 _ _ _ _ _ _
  · exact unpack_25 _ _ _ _ _ _ h
  · exact unpack_26 _ _ _ _ _ _ h
  · exact unpack_27 _ _ _ _ _ _ h
  · exact unpack_28 _ _ _ _ _ _
  · exact unpack_29 _ _ _ _ _ _

theorem upper_const {y : ℝ} (hy : y ∈ Ioo lo hi) :
    rowMark y 36 = upperStraight (solalpha y) (sollambda y) (solell y) y := by
  funext v
  unfold rowMark frame mark
  rw [unpack_36 _ _ _ _ _ _ (guard_line hy v),(scale_properties hy).2.1,(scale_properties hy).2.2]
  rfl

theorem upper_mark {y : ℝ} (hy : y ∈ Ioo lo hi) (j : Fin 4) (v : ℝ) :
    rowMark y (37+j.val) v = high y v (lineX y v) (lineZ y v) j := by
  have h := guard_line hy v
  unfold rowMark frame mark high lineX
  fin_cases j
  · change arm (physicalFrame (cubeScale y) (secondScale y) (solell y)) (armCore (cubeScale y) (secondScale y) v (lineY y v) (lineZ y v)) v 37 = _
    rw [unpack_37 _ _ _ _ _ _ h,(scale_properties hy).2.1,(scale_properties hy).2.2]
    rfl
  · change arm (physicalFrame (cubeScale y) (secondScale y) (solell y)) (armCore (cubeScale y) (secondScale y) v (lineY y v) (lineZ y v)) v 38 = _
    rw [unpack_38 _ _ _ _ _ _ h,(scale_properties hy).2.1,(scale_properties hy).2.2]
    rfl
  · change arm (physicalFrame (cubeScale y) (secondScale y) (solell y)) (armCore (cubeScale y) (secondScale y) v (lineY y v) (lineZ y v)) v 39 = _
    rw [unpack_39 _ _ _ _ _ _,(scale_properties hy).2.1,(scale_properties hy).2.2]
    rfl
  · change arm (physicalFrame (cubeScale y) (secondScale y) (solell y)) (armCore (cubeScale y) (secondScale y) v (lineY y v) (lineZ y v)) v 40 = _
    rw [unpack_40 _ _ _ _ _ _,(scale_properties hy).2.1,(scale_properties hy).2.2]
    rfl

theorem top_intercept (y : ℝ) : intercept y 3 = 0 := by
  norm_num [intercept,high,upperPositive]

theorem top_affine (y : ℝ) (j : Fin 4) :
    quintic y (37+j.val) = intercept y j ∧
      sextic y (37+j.val)-quintic y (37+j.val) = slope y j := by
  fin_cases j
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  exact ⟨(top_intercept y).symm,add_sub_cancel_left ..⟩

theorem upper_equation {y : ℝ} (hy : y ∈ Ioo lo hi) (j : Fin 4) (v : ℝ) :
    rowMark y (37+j.val) v = fittedRow y (37+j.val) v := by
  rw [upper_mark hy,fittedRow,(top_affine y j).2,(top_affine y j).1]
  have e : lineX y v = -1-y+tangentSlope y*v := by unfold lineX lineY; ring
  rw [e]
  exact upper_common_line _ _ _ _ _ _ _ _

theorem tail_41 (y v : ℝ) : rowMark y 41 v = fittedRow y 41 v := by
  rw [rowMark,Radial.arm_41]
  change 0 = 0+v*((0+0)-0)
  ring

theorem upper_cases {i : ℕ} (hi : i < 48) (hd : degreeAt i ≤ 24) (h : 36 ≤ i) :
    i = 36 ∨ (∃ j : Fin 4, i = 37+j.val) ∨ i = 41 := by
  unfold degreeAt at hd
  by_cases he : 37 ≤ i ∧ i ≤ 40
  · exact Or.inr (Or.inl ⟨⟨i-37,by omega⟩,by simp; omega⟩)
  omega

theorem mark_value {y v : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : listed y v) {i : ℕ} (hi : i < 48) (hd : degreeAt i ≤ 24) :
    rowMark y i v = fittedRow y i v := by
  by_cases h : i < 36
  · have hr : rowError y v = (0,0) := lower_rows hy hp hv
    rw [lower_equation hy i h hd,hr]
    simp [correction]
  rcases upper_cases hi hd (le_of_not_gt h) with rfl | ⟨j,rfl⟩ | rfl
  · have hm : rowMark y 36 v = solH0 y + v*solH1 y := by
      rw [upper_const hy]
      exact (mark_interpolation hy hp hv).1
    rw [hm]
    change _ = solH0 y + v*((solH0 y+solH1 y)-solH0 y)
    rw [add_sub_cancel_left]
  · exact upper_equation hy j v
  exact tail_41 y v

theorem fitted_jet (y : ℝ) (i : ℕ) :
    HasDerivAt (fittedRow y i) (sextic y i-quintic y i) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (quintic y i)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (sextic y i-quintic y i))
  rw [one_mul,zero_add] at h
  exact h

theorem mark_jet {y : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    {i : ℕ} (hi : i < 48) (hd : degreeAt i ≤ 24) :
    HasDerivAt (rowMark y i) (sextic y i-quintic y i) 0 := by
  by_cases h : i < 36
  · have he := (fitted_jet y i).add (correction_jet hp (cubeScale y) (secondScale y) i)
    rw [add_zero] at he
    rw [funext (lower_equation hy i h hd)]
    exact he
  rcases upper_cases hi hd (le_of_not_gt h) with rfl | ⟨j,rfl⟩ | rfl
  · rw [upper_const hy]
    change HasDerivAt _ ((solH0 y+solH1 y)-solH0 y) 0
    rw [add_sub_cancel_left]
    exact upper_straight_jet hp
  · rw [funext (upper_equation hy j)]
    exact fitted_jet y _
  rw [funext (tail_41 y)]
  exact fitted_jet y _

#print axioms lower_equation
#print axioms upper_equation
#print axioms mark_value
#print axioms mark_jet
end
end StructureCompetition.Physical45.CompensationRoots.SevenActual
