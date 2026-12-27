module

public import StructureCompetition.Marks45.Gap
public import StructureCompetition.Marks45.NilSmooth

/-!
# The coordinates of the compact boxes

NIL-PHYSICAL-44.md §3. The shape defining each box is always the
nilpotent one. The shape compared across different actual roots is
evaluated with the actual table.
-/

@[expose] public section
namespace StructureCompetition.Marks45
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

open scoped ContDiff

def decodeBox (d : Chart) := leaveNil (fromGap d)
def encodeBox (z : Chart) := toGap (enterNil z)
def boxMap (s : TableEntries) (d : Chart) := model s (decodeBox d)
def boxShape (s : TableEntries) (d : Chart) := shape s (decodeBox d)

theorem box_pure (d : Chart) : boxShape 0 d = getFour d.2.1 :=
  restore_pure (fromGap d)

theorem box_disc (d : Chart) : discriminant (decodeBox d) = d.2.2.2.2^2 :=
  fromGap_disc d

theorem box_positions {d : Chart} (h : positiveGap d) :
    plus (decodeBox d) = (d.2.2.2.1+d.2.2.2.2)/2 ∧
    minus (decodeBox d) = (d.2.2.2.1-d.2.2.2.2)/2 :=
  gap_positions h

theorem box_encode {d : Chart} (h : positiveGap d) : encodeBox (decodeBox d) = d := by
  rw [encodeBox,decodeBox,enter_leave,gap_inverse h]

theorem box_decode {z : Chart} (h : 0 < discriminant z) : decodeBox (encodeBox z) = z := by
  rw [decodeBox,encodeBox,disc_inverse (show 0 < discriminant (enterNil z) from h),leave_enter]

theorem box_positive {d : Chart} (h : positiveGap d) : 0 < discriminant (decodeBox d) := by
  rw [box_disc]
  exact sq_pos_of_pos h

theorem encode_positive {z : Chart} (h : 0 < discriminant z) : positiveGap (encodeBox z) := by
  unfold encodeBox enterNil
  rw [nil_shape]
  exact to_gap_pos (z:=replaceFour z (nilValues z)) h

def boxEquiv : {d : Chart // positiveGap d} ≃ {z : Chart // 0 < discriminant z} where
  toFun d := ⟨decodeBox d.val,box_positive d.property⟩
  invFun z := ⟨encodeBox z.val,encode_positive z.property⟩
  left_inv d := Subtype.ext (box_encode d.property)
  right_inv z := Subtype.ext (box_decode z.property)

theorem decode_smooth : ContDiff ℝ ω decodeBox := by
  have h : ContDiff ℝ ω fromGap := by
    unfold fromGap withLast
    fun_prop
  exact leave_smooth.comp h

theorem toGap_smooth {z : Chart} (h : 0 < discriminant z) : ContDiffAt ℝ ω toGap z := by
  have hr := (discriminant_smooth z).sqrt h.ne'
  unfold toGap withLast
  fun_prop

theorem encode_smooth {z : Chart} (h : 0 < discriminant z) : ContDiffAt ℝ ω encodeBox z := by
  have hp : 0 < discriminant (enterNil z) := by
    rw [enterNil,nil_shape]
    exact h
  exact (toGap_smooth hp).comp z enter_smooth.contDiffAt

end
end StructureCompetition.Marks45
