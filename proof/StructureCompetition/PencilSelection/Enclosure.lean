module

public import StructureCompetition.PencilSelection.DyadicRounding

/-!
# Closed balls with a failure flag at a possible pole

PENCIL-SELECTION.md §1. Each integer pair denotes a midpoint and a
radius in units of 2^-224. An unresolved division propagates a false
flag and can never be used to certify a strict inequality.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure Enclosure where
  mid : ℤ
  rad : ℕ
  valid : Bool

def Enclosure.holds (b : Enclosure) (x : ℝ) : Prop :=
  b.valid = true → |x*jetUnit-(b.mid:ℝ)| ≤ b.rad

def Enclosure.plus (a b : Enclosure) : Enclosure :=
  ⟨a.mid+b.mid,a.rad+b.rad,a.valid && b.valid⟩

def Enclosure.negate (a : Enclosure) : Enclosure := ⟨-a.mid,a.rad,a.valid⟩

def Enclosure.times (a b : Enclosure) : Enclosure :=
  ⟨a.mid*b.mid/jetUnit,
    (a.mid.natAbs*b.rad+a.rad*b.mid.natAbs+a.rad*b.rad)/jetUnit+2,a.valid && b.valid⟩

def Enclosure.reciprocal (a : Enclosure) : Enclosure :=
  ⟨(jetUnit:ℤ)^2/a.mid,(jetUnit^2*a.rad)/(a.mid.natAbs*(a.mid.natAbs-a.rad))+2,
    a.valid && decide (a.rad < a.mid.natAbs)⟩

def Enclosure.above (a : Enclosure) := a.valid && decide ((a.rad:ℤ) < a.mid)

variable {a b : Enclosure} {x y : ℝ}

theorem Enclosure.holds.add (h : a.holds x) (k : b.holds y) : (a.plus b).holds (x+y) := by
  intro hh
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  simp only [plus,Int.cast_add,Nat.cast_add,add_mul,add_sub_add_comm]
  exact (abs_add_le ..).trans (add_le_add (h ha) (k hb))

theorem Enclosure.holds.neg (h : a.holds x) : a.negate.holds (-x) := by
  intro hh
  rw [show a.negate.mid = -a.mid from rfl,Int.cast_neg,neg_mul,neg_sub_neg,abs_sub_comm]
  exact h hh

theorem Enclosure.holds.mul (h : a.holds x) (k : b.holds y) :
    (a.times b).holds (x*y) := by
  intro hh
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  have hz : 0 < jetUnit := by unfold jetUnit;positivity
  have hu := jetUnit_pos
  apply rounded_ball (by positivity) hz
  rw [Int.cast_mul,Int.cast_natCast]
  have he : |x*y*jetUnit-(a.mid:ℝ)*b.mid/jetUnit| * jetUnit =
      |x*jetUnit*(y*jetUnit)-(a.mid:ℝ)*b.mid| := by
    conv_lhs =>
      rhs
      rw [← abs_of_pos hu]
    rw [← abs_mul,sub_mul,div_mul_cancel₀ _ hu.ne']
    congr 2
    ring
  rw [he]
  simp only [Nat.cast_add,Nat.cast_mul,Nat.cast_natAbs,Int.cast_abs]
  exact midpoint_mul (h ha) (k hb)

theorem Enclosure.holds.inv (h : a.holds x) : a.reciprocal.holds x⁻¹ := by
  intro hh
  obtain ⟨ha,hb⟩ := Bool.and_eq_true_iff.mp hh
  have hn : a.rad < a.mid.natAbs := of_decide_eq_true hb
  have hp := (Nat.zero_le _).trans_lt hn
  apply rounded_ball (Int.natAbs_pos.mp hp) (Nat.mul_pos hp (Nat.sub_pos_of_lt hn))
  have hm : (a.rad:ℝ) < a.mid.natAbs := by exact_mod_cast hn
  rw [Nat.cast_natAbs,Int.cast_abs] at hm
  simp only [Nat.cast_mul,Nat.cast_pow,Nat.cast_sub hn.le,Int.cast_pow,Int.cast_natCast,
    Nat.cast_natAbs,Int.cast_abs]
  exact midpoint_inverse (h ha) hm

theorem Enclosure.holds.pos (h : a.holds x) (ha : a.above = true) : 0 < x := by
  obtain ⟨hv,hb⟩ := Bool.and_eq_true_iff.mp ha
  have he : (a.rad:ℝ) < a.mid := by exact_mod_cast (of_decide_eq_true hb)
  exact pos_of_mul_pos_left (by linarith only [he,(abs_le.mp (h hv)).1] :
    0 < x*jetUnit) jetUnit_pos.le

end
end StructureCompetition.PencilSelection
