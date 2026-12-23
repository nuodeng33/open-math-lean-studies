module

public import StructureCompetition.PencilSelection.DistinctReadings

/-!
# Integer boxes for the two observed input vectors

ONE-DIRECTION-SHARED.md §3. Read the coordinates of A and G in the
actual pencil basis. The last component records the previously
unobserved cubic row.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def realTrace (p : FullTrace CheckedScalar) : FullTrace ℝ :=
  ⟨⟨p.m.val,p.a.val,p.b.val,p.c.val,p.d.val,p.p.val,p.i.val,p.j.val,
    p.x.val,p.y.val⟩,p.z.val⟩

def checkedHead (z : InBox) : FullTrace CheckedScalar :=
  let u := checkedOperand z 7
  let v := checkedOperand z 11
  let s := u.plus v
  let r := checkedPolar (checkedPrefix z) u v
  ⟨⟨checkedOne,s.a,s.b,s.c,s.d,r.p,r.i,r.j,r.x,r.y⟩,r.z⟩

def checkedLow (z : InBox) : FullTrace CheckedScalar :=
  let s := checkedCross z
  let r := checkedLowerRows z
  ⟨⟨checkedZero,s.a,s.b,s.c,s.d,r.p,r.i,r.j,r.x,r.y⟩,r.z⟩

def checkedLine (p q : FullTrace CheckedScalar) (v : CheckedScalar) : FullTrace CheckedScalar :=
  ⟨⟨p.m+v*q.m,p.a+v*q.a,p.b+v*q.b,p.c+v*q.c,p.d+v*q.d,
    p.p+v*q.p,p.i+v*q.i,p.j+v*q.j,p.x+v*q.x,p.y+v*q.y⟩,p.z+v*q.z⟩

theorem real_head (z : InBox) : realTrace (checkedHead z) = headReadings z.val := rfl

theorem real_low (z : InBox) : realTrace (checkedLow z) = lowReadings z.val := rfl

theorem real_line (p q : FullTrace CheckedScalar) (v : CheckedScalar) :
    realTrace (checkedLine p q v) = (realTrace p).combine (realTrace q) 1 v.val := by
  simp only [FullTrace.combine,one_mul]
  rfl

def realQuadratic (q : Quadratic CheckedScalar) : Quadratic ℝ :=
  ⟨q.a.val,q.b.val,q.c.val⟩

def checkedSide (m a b c p i x k : CheckedScalar) : Quadratic CheckedScalar :=
  let N := 2*b*c+k*b.sq
  let T := 2*a*b
  ⟨2*k, -(2*a*c)+4*m*i-k*T,2*(a.sq*x+N*p-4*m*p*x)-T*i⟩

def checkedLast (p : FullTrace CheckedScalar) (k : CheckedScalar) : Quadratic CheckedScalar :=
  let N := 2*p.c*p.d+k*p.b.sq
  ⟨-(2*k),2*k*p.a*p.b,-2*(p.a.sq*p.z+p.p*N)+8*p.m*p.p*p.z+
    2*(p.a*p.c*p.j+p.a*p.d*p.i)-4*p.m*p.i*p.j⟩

theorem real_side (m a b c p i x k : CheckedScalar) :
    realQuadratic (checkedSide m a b c p i x k) =
      side m.val a.val b.val c.val p.val i.val x.val 0 0 0 k.val := by
  simp only [side,mul_zero,add_zero,sub_zero,zero_add,zero_sub]
  rfl

theorem real_last (p : FullTrace CheckedScalar) (k : CheckedScalar) :
    realQuadratic (checkedLast p k) =
      lastSide (realTrace p).m (realTrace p).a (realTrace p).b (realTrace p).c
        (realTrace p).d (realTrace p).p (realTrace p).i (realTrace p).j (realTrace p).z
        0 0 0 0 k.val := by
  simp only [lastSide,mul_zero,zero_mul,add_zero,sub_zero,zero_add,zero_sub]
  rfl

end
end StructureCompetition.PencilSelection
