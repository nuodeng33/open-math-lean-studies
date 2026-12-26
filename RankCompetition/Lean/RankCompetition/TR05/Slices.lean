import RankCompetition.TR05.Layout

/-! The first two test slices agree exactly with the simultaneous linear
system solved in PencilSweep. -/

set_option autoImplicit false
noncomputable section

open NLA.Statements.TR06
open Set MeasureTheory
open scoped ENNReal
namespace RankCompetition.TR05

variable {d r : ℕ} {n : Fin d → ℕ}

open Filter NLA.TR06.Segre
open scoped Topology

namespace Pair
variable {p : Entry n} {a b : Fin r}
open Finset
open RankCompetition.TR05.Pencil

namespace Layout

variable (H : Layout n r)
variable (z : Space H.p r)

def spot (i : Fin (n H.A)) (j : Fin (n H.B)) (k : Fin (n H.C)) : Sites n :=
  ⟨H.A,H.B,H.C,H.ab,H.ac,H.bc,i,j,k⟩

def motion : Motion (Fin r) (Fin (n H.B)) (Fin (n H.C)) where
  a := z (time H.p H.b)
  b := move z H.a H.A H.e
  c := move z H.b H.A H.e
  x := move z H.a H.B
  y := move z H.a H.C
  u := move z H.b H.B
  v := move z H.b H.C
  A := fun l => z (time H.p l)
  B := fun l => z (time H.p l)*slope l + move z l H.A H.e
  P := fun l => move z l H.B
  Q := fun l => move z l H.C

theorem low_row {l} (hl : l ∈ H.frame.s) (j : Fin (n H.B)) (k : Fin (n H.C)) :
    (H.spot (H.p H.A) j k).simple H.sample z l = H.frame.low (H.motion z) l j k := by
  simp only [spot,Sites.simple,Sites.triple,H.amp hl,H.ord_A hl,H.ord_B hl,H.ord_C hl,move_pivot,
    Frame.low, Frame.row, motion, show mark (H.p H.A) H.e=0 by simp [mark,H.e0.symm],
    show mark (H.p H.A) (H.p H.A)=1 by simp [mark]]
  ring

theorem high_row {l} (hl : l ∈ H.frame.s) (j : Fin (n H.B)) (k : Fin (n H.C)) :
    (H.spot H.e j k).simple H.sample z l = H.frame.high (H.motion z) l j k := by
  simp only [spot,Sites.simple,Sites.triple,H.amp hl,H.ord_A hl,H.ord_B hl,H.ord_C hl,
    Frame.high, Frame.row, motion, show H.frame.w=slope from rfl,
    show mark H.e (H.p H.A)=0 by simp [mark,H.e0],show mark H.e H.e=1 by simp [mark]]
  ring

theorem low_slice (j : Fin (n H.B)) (k : Fin (n H.C)) :
    let s := H.spot (H.p H.A) j k
    s.mixed H.a H.b H.sample z + (s.simple H.sample z H.b +
      ∑ l ∈ ordinary H.a H.b, s.simple H.sample z l) = H.frame.slice0 (H.motion z) j k := by
  let s := H.spot (H.p H.A) j k
  have hsum : ∑ l ∈ ordinary H.a H.b, s.simple H.sample z l =
      ∑ l ∈ H.frame.s, H.frame.low (H.motion z) l j k := sum_congr rfl fun l h => H.low_row z h j k
  change s.mixed H.a H.b H.sample z + (s.simple H.sample z H.b + _) = _
  rw [hsum]
  simp only [s,spot,Sites.simple,Sites.mixed,Sites.triple,H.amp_b,H.base_b,H.move_aA,H.move_aB,
    H.move_aC,move_pivot, Frame.slice0,motion,
    show mark (H.p H.A) H.e=0 by simp [mark,H.e0.symm],
    show mark (H.p H.A) (H.p H.A)=1 by simp [mark],
    show H.frame.o=H.p H.B from rfl,show H.frame.p=H.f H.b from rfl,
    show H.frame.z=H.p H.C from rfl,show H.frame.q=H.g H.b from rfl]
  ring

theorem high_slice (j : Fin (n H.B)) (k : Fin (n H.C)) :
    let s := H.spot H.e j k
    s.mixed H.a H.b H.sample z + (s.simple H.sample z H.b +
      ∑ l ∈ ordinary H.a H.b, s.simple H.sample z l) = H.frame.slice1 (H.motion z) j k := by
  let s := H.spot H.e j k
  have hsum : ∑ l ∈ ordinary H.a H.b, s.simple H.sample z l =
      ∑ l ∈ H.frame.s, H.frame.high (H.motion z) l j k := sum_congr rfl fun l h => H.high_row z h j k
  change s.mixed H.a H.b H.sample z + (s.simple H.sample z H.b + _) = _
  rw [hsum]
  simp only [s,spot,Sites.simple,Sites.mixed,Sites.triple,H.amp_b,H.base_b,H.move_aA,H.move_aB,
    H.move_aC,Frame.slice1,motion,
    show mark H.e (H.p H.A)=0 by simp [mark,H.e0],show mark H.e H.e=1 by simp [mark],
    show H.frame.o=H.p H.B from rfl,show H.frame.p=H.f H.b from rfl,
    show H.frame.z=H.p H.C from rfl,show H.frame.q=H.g H.b from rfl]
  ring

def LineZero : Prop :=
  ∀ q, HasDerivAt (fun t : ℝ => boundary H.a H.b (H.sample+t • z) q) 0 0

theorem null_of_line (h : H.LineZero z) : H.frame.Null (H.motion z) where
  xo := move_pivot _ _ _
  yz := move_pivot _ _ _
  uo := move_pivot _ _ _
  vz := move_pivot _ _ _
  po := fun _ _ => move_pivot _ _ _
  qz := fun _ _ => move_pivot _ _ _
  lo := fun i j => (H.low_slice z i j).symm.trans (Sites.response _ H.sep _ _ h)
  hi := fun i j => (H.high_slice z i j).symm.trans (Sites.response _ H.sep _ _ h)

end Layout
end Pair
end RankCompetition.TR05
