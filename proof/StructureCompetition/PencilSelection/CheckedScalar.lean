module

public import StructureCompetition.PencilSelection.Enclosure

/-!
# Real operations with certified enclosures

PENCIL-SELECTION.md §1. The real component keeps the exact formula.
Each flag is tested only on the integer enclosure, so no oracle for
a sign in the reals is needed.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

structure CheckedScalar where
  val : ℝ
  box : Enclosure
  proof : box.holds val

instance : Add CheckedScalar := ⟨fun a b => ⟨_,_,a.proof.add b.proof⟩⟩
instance : Neg CheckedScalar := ⟨fun a => ⟨_,_,a.proof.neg⟩⟩
instance : Mul CheckedScalar := ⟨fun a b => ⟨_,_,a.proof.mul b.proof⟩⟩
instance : Inv CheckedScalar := ⟨fun a => ⟨_,_,a.proof.inv⟩⟩
instance : Sub CheckedScalar := ⟨fun a b =>
  ⟨a.val-b.val,a.box.plus b.box.negate,by rw [sub_eq_add_neg];exact a.proof.add b.proof.neg⟩⟩
instance : Div CheckedScalar := ⟨fun a b =>
  ⟨a.val/b.val,a.box.times b.box.reciprocal,by rw [div_eq_mul_inv];exact a.proof.mul b.proof.inv⟩⟩

def CheckedScalar.sq (a : CheckedScalar) : CheckedScalar :=
  ⟨a.val^2,a.box.times a.box,by rw [pow_two];exact a.proof.mul a.proof⟩

instance (n : ℕ) : OfNat CheckedScalar n where
  ofNat := ⟨n,⟨(n:ℤ)*jetUnit,0,true⟩,by intro _;simp⟩

def CheckedScalar.positive (x : CheckedScalar) : Bool := x.box.above

def CheckedScalar.negative (x : CheckedScalar) : Bool := (-x).positive

def CheckedScalar.nonzero (x : CheckedScalar) : Bool := x.positive || x.negative

theorem CheckedScalar.pos {x : CheckedScalar} (h : x.positive = true) : 0 < x.val :=
  x.proof.pos h

theorem CheckedScalar.neg {x : CheckedScalar} (h : x.negative = true) : x.val < 0 :=
  neg_pos.mp (pos (x := -x) h)

theorem CheckedScalar.ne {x : CheckedScalar} (h : x.nonzero = true) : x.val ≠ 0 := by
  rcases Bool.or_eq_true_iff.mp h with h|h
  · exact (pos h).ne'
  exact (neg h).ne

def exactDyad (m : ℤ) : CheckedScalar :=
  ⟨jetScalar m,⟨m,0,true⟩,by intro _;simp [jetScalar,div_mul_cancel₀ _ jetUnit_pos.ne']⟩

def aroundDyad (m : ℤ) (r : ℕ) (x : ℝ) (h : |x-jetScalar m| ≤ (r:ℝ)/jetUnit) :
    CheckedScalar :=
  ⟨x,⟨m,r,true⟩,by
    intro _
    have hh := (le_div_iff₀ jetUnit_pos).mp h
    conv_lhs at hh =>
      rhs
      rw [← abs_of_pos jetUnit_pos]
    rw [← abs_mul,sub_mul,jetScalar,div_mul_cancel₀ _ jetUnit_pos.ne'] at hh
    exact hh⟩

end
end StructureCompetition.PencilSelection
