module

public import BCWire.Shared

/-! PAIR-CHARTS. Recover C gate parameters with both twelve inputs at the fifth gate. -/
@[expose] public section
namespace MultiplicationBudget.BCWire
open Filter Topology Set ABCCommon Polynomial
noncomputable section

open AScalar BCScalar

namespace C

def fifth (p : Prefix) (s : Four) (t : Four) : Pivot Five 24 :=
  p.twelve.gate p.twelve t s

def sixth (p : Prefix) (s : Four) (t : Four) (i : Three) (j : Five) : Pivot Six 32 :=
  (fifth p s t).gate p.eight j i

structure Wire where
  p : Prefix
  s : Four
  t : Four
  i : Three
  j : Five
  off : ℝ
  out : Seven

def Wire.head (w : Wire) := sixth w.p w.s w.t w.i w.j
def Wire.value (w : Wire) := w.head.all.put (C w.off) w.out
lemma Wire.mem (w : Wire) : w.value ∈ w.head.rows :=
  w.head.all.insert (const_mem w.head.all.one _) le_rfl w.out

lemma Wire.actual (w : Wire) (P : ℝ[X]) (h : P ∈ w.head.rows) (hd : P.natDegree = 32) :
    BCScalar.Path .C P := by
  have stage : Stage .C w.p.eight.rows w.p.twelve.rows (fifth w.p w.s w.t).rows :=
    ⟨w.p.grow,w.p.four,w.p.twelve.via w.p.twelve le_rfl w.t w.s⟩
  refine ⟨hd,_,_,_,_,stage,?_,h⟩
  exact (fifth w.p w.s w.t).via w.p.eight (le_trans le_sup_left le_sup_left) w.j w.i

lemma sixth_linear (p : Prefix) (s : Four) (t : Four) (i : Three) (j : Five) :
    (sixth p s t i j).all.linear := by
  apply Slots.linear_next
  apply Slots.linear_next
  apply Slots.linear_next
  apply Slots.linear_next
  apply Slots.linear_next
  apply Slots.linear_next
  intro f a
  simp only [low2,first,zero_add,add_comm]

theorem decode {P : ℝ[X]} (h : BCScalar.Path .C P) :
    ∃ w : Wire, w.p.x.2 = 0 ∧ w.value = P := by
  obtain ⟨_,A,W,Y,Z,h,hl,hy⟩ := h
  obtain ⟨p,hp,rfl⟩ := recover_prefix h
  obtain ⟨t,s,rfl⟩ := p.twelve.inverse p.twelve
    (fun _ hg _ => hg) h.five
  let y := fifth p s t
  obtain ⟨j,i,rfl⟩ := y.inverse p.eight
    (fun _ hg dg => p.twelve.drop (y.drop hg (by omega)) (by omega)) hl
  obtain ⟨off,out,he⟩ := finish hy (sixth_linear p s t i j)
  exact ⟨⟨p,s,t,i,j,off,out⟩,hp,he⟩

end C

end
end MultiplicationBudget.BCWire
