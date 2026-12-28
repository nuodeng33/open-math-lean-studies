import Chapter10SelectChart

/-! All arm equations at a retained mark and the jet at the double mark. -/
namespace StructureCompetition.Physical45.CompensationRoots.Chosen
open Marks45 Set Filter Topology SevenActual
open Radial (arm degreeAt target)
noncomputable section
set_option autoImplicit false
set_option maxRecDepth 10000
set_option maxHeartbeats 3000000


variable (u : Config)

def high (_y v X Z : ℝ) : Fin 4 → ℝ :=
  upperPositive (u.p.a) (u.p.l) (u.p.e) v X Z

def intercept (y : ℝ) : Fin 4 → ℝ := high u y 0 (-1-y) 0
def slope (y : ℝ) : Fin 4 → ℝ := high u y 1 (-1-y+tangentSlope y) 0 - intercept u y

def quintic (y : ℝ) (i : ℕ) : ℝ :=
  if i < 36 then qLayer (u.k) (u.n) i
  else if i = 36 then u.p.h
  else if h : i ≤ 39 then intercept u y ⟨i-37,by omega⟩ else 0

def sextic (y : ℝ) (i : ℕ) : ℝ :=
  if i < 36 then sLayer (u.k) (u.n) i
  else quintic u y i + if i = 36 then u.p.s
  else if h : i ≤ 40 then slope u y ⟨i-37,by omega⟩ else 0

def cubicTarget (y : ℝ) : Cubic :=
  fun i => target (frame u) (sextic u y) (quintic u y) (i.val + 12*3)

def rowMark (y : ℝ) (i : ℕ) (v : ℝ) := arm (frame u) (mark u y v) v i

def fittedRow (y : ℝ) (i : ℕ) (v : ℝ) := quintic u y i + v*(sextic u y i - quintic u y i)

theorem lower_equation {y : ℝ} (hy : y ∈ Ioo lo hi) (i : ℕ)
    (hi : i < 36) (hd : degreeAt i ≤ 24) (v : ℝ) :
    rowMark u y i v = fittedRow u y i v +
      correction (u.k) (u.n) i (rowError y v) := by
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
    rowMark u y 36 = upperStraight (u.p.a) (u.p.l) (u.p.e) y := by
  funext v
  unfold rowMark frame mark
  rw [unpack_36 _ _ _ _ _ _ (guard_line hy v),u.cube,u.prod]
  rfl

theorem upper_mark {y : ℝ} (hy : y ∈ Ioo lo hi) (j : Fin 4) (v : ℝ) :
    rowMark u y (37+j.val) v = high u y v (lineX y v) (lineZ y v) j := by
  have h := guard_line hy v
  unfold rowMark frame mark high lineX
  fin_cases j
  · change arm (physicalFrame (u.k) (u.n) (u.p.e)) (armCore (u.k) (u.n) v (lineY y v) (lineZ y v)) v 37 = _
    rw [unpack_37 _ _ _ _ _ _ h,u.cube,u.prod]
    rfl
  · change arm (physicalFrame (u.k) (u.n) (u.p.e)) (armCore (u.k) (u.n) v (lineY y v) (lineZ y v)) v 38 = _
    rw [unpack_38 _ _ _ _ _ _ h,u.cube,u.prod]
    rfl
  · change arm (physicalFrame (u.k) (u.n) (u.p.e)) (armCore (u.k) (u.n) v (lineY y v) (lineZ y v)) v 39 = _
    rw [unpack_39 _ _ _ _ _ _,u.cube,u.prod]
    rfl
  · change arm (physicalFrame (u.k) (u.n) (u.p.e)) (armCore (u.k) (u.n) v (lineY y v) (lineZ y v)) v 40 = _
    rw [unpack_40 _ _ _ _ _ _,u.cube,u.prod]
    rfl

theorem top_intercept (y : ℝ) : intercept u y 3 = 0 := by
  norm_num [intercept,high,upperPositive]

theorem top_affine (y : ℝ) (j : Fin 4) :
    quintic u y (37+j.val) = intercept u y j ∧
      sextic u y (37+j.val)-quintic u y (37+j.val) = slope u y j := by
  fin_cases j
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  · exact ⟨rfl,add_sub_cancel_left ..⟩
  exact ⟨(top_intercept u y).symm,add_sub_cancel_left ..⟩

theorem upper_equation {y : ℝ} (hy : y ∈ Ioo lo hi) (j : Fin 4) (v : ℝ) :
    rowMark u y (37+j.val) v = fittedRow u y (37+j.val) v := by
  rw [upper_mark u hy,fittedRow,(top_affine u y j).2,(top_affine u y j).1]
  have e : lineX y v = -1-y+tangentSlope y*v := by unfold lineX lineY; ring
  rw [e]
  exact upper_common_line _ _ _ _ _ _ _ _

theorem tail_41 (y v : ℝ) : rowMark u y 41 v = fittedRow u y 41 v := by
  rw [rowMark,Radial.arm_41]
  change 0 = 0+v*((0+0)-0)
  ring


def Retained (y v : ℝ) : Prop :=
  listed y v ∧ u.p.curve y v = u.p.h + v*u.p.s

theorem mark_value {y v : ℝ} (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    (hv : Retained u y v) {i : ℕ} (hi : i < 48) (hd : degreeAt i ≤ 24) :
    rowMark u y i v = fittedRow u y i v := by
  by_cases h : i < 36
  · have hr : rowError y v = (0,0) := lower_rows hy hp hv.1
    rw [lower_equation u hy i h hd,hr]
    simp [correction]
  rcases upper_cases hi hd (le_of_not_gt h) with rfl | ⟨j,rfl⟩ | rfl
  · have hm : rowMark u y 36 v = u.p.h + v*u.p.s := by
      rw [upper_const u hy]
      exact hv.2
    rw [hm]
    change _ = u.p.h + v*((u.p.h+u.p.s)-u.p.h)
    rw [add_sub_cancel_left]
  · exact upper_equation u hy j v
  exact tail_41 u y v

theorem fitted_jet (y : ℝ) (i : ℕ) :
    HasDerivAt (fittedRow u y i) (sextic u y i-quintic u y i) 0 := by
  have h := (hasDerivAt_const (0:ℝ) (quintic u y i)).add
    ((hasDerivAt_id' (0:ℝ)).mul_const (sextic u y i-quintic u y i))
  rw [one_mul,zero_add] at h
  exact h

theorem mark_jet {y : ℝ} (s : HasDerivAt (u.p.curve y) u.p.s 0) (hy : y ∈ Ioo lo hi) (hp : Phi y = 0)
    {i : ℕ} (hi : i < 48) (hd : degreeAt i ≤ 24) :
    HasDerivAt (rowMark u y i) (sextic u y i-quintic u y i) 0 := by
  by_cases h : i < 36
  · have he := (fitted_jet u y i).add (correction_jet hp (u.k) (u.n) i)
    rw [add_zero] at he
    rw [funext (lower_equation u hy i h hd)]
    exact he
  rcases upper_cases hi hd (le_of_not_gt h) with rfl | ⟨j,rfl⟩ | rfl
  · rw [upper_const u hy]
    change HasDerivAt _ ((u.p.h+u.p.s)-u.p.h) 0
    rw [add_sub_cancel_left]
    exact s
  · rw [funext (upper_equation u hy j)]
    exact fitted_jet u y _
  rw [funext (tail_41 u y)]
  exact fitted_jet u y _

theorem lower_target (y : ℝ) (n : ℕ) (h : n < 36) :
    target (frame u) (sextic u y) (quintic u y) n =
      target (frame u) (sLayer (u.k) (u.n)) (qLayer (u.k) (u.n)) n :=
  target_congr _ (fun _ hi => ite_eq_left (hi.trans_lt h)) (fun _ hi => ite_eq_left (hi.trans_lt h))

theorem readback_39 (y : ℝ) (z : Marks45.Chart) (hz : z.1 = frame u)
    (hF : ∀ n < 48, Radial.hi z n = sextic u y n)
    (hG : ∀ n < 48, Radial.lo z n = quintic u y n) :
    model 0 z = nil (cubicTarget u y) := by
  funext a
  obtain ⟨l,b,n⟩ := slot_bounds a
  rw [Radial.packed_model,Radial.target_eq,hz]
  have le : Radial.address (slot a) < 48 := by unfold Radial.address; omega
  rw [target_congr _ (fun i hi => hF i (hi.trans_lt le)) (fun i hi => hG i (hi.trans_lt le))]
  unfold Radial.address nil
  by_cases s : slot a % 4 = 3
  · rw [dite_eq_left (show slot a % 4 = 3 ∧ slot a/4 < 10 from ⟨s,by omega⟩)]
    exact congrArg (target (frame u) (sextic u y) (quintic u y)) (by change _ = slot a/4+12*3; rw [s])
  rw [dite_eq_right (fun h => s h.1),lower_target u _ _ (by omega)]
  have hs : slot a % 4 = 0 ∨ slot a % 4 = 1 ∨ slot a % 4 = 2 := by omega
  rcases hs with h | h | h
  · rw [h]
    exact layer_0 _ _ _ _ (by omega) (by omega)
  · rw [h]
    exact layer_1 _ _ _ _ (by omega) (by omega)
  rw [h]
  exact layer_2 _ _ _ _ (by omega) (by omega)

#print axioms mark_value
#print axioms mark_jet
#print axioms readback_39
end
end StructureCompetition.Physical45.CompensationRoots.Chosen
