module
public import TiltedClosure
public import StructureCompetition.PencilSelection.Program
public import Hist56.Planes

@[expose] public section

-- EightGatePrograms.lean
section

/-! MF-25 Ch.6: each complete real degree-56 chart is realized by exactly eight
multiplications from 1, X in the monograph's actual free-linear Program.
Cancellations are free subtraction of a preceding register, not a ninth gate. -/

namespace MF25.ChapterSix.HistoryJets
open Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.Quartic Set
noncomputable section

private theorem payScale {V : Reg} {q : Pol} (r : ℝ) (h : q ∈ V) : C r*q ∈ V := by
  simpa only [Polynomial.smul_eq_C_mul] using V.smul_mem r h

private theorem payConst {V : Reg} (h : (1 : Pol) ∈ V) (r : ℝ) : C r ∈ V := by
  simpa only [mul_one] using payScale r h

private theorem payDrop {V : Reg} {n : ℕ} {a b q : Pol} (g : Program initial n V)
    (ha : a ∈ V) (hb : b ∈ V) (hq : q ∈ V) :
    Program initial (n+1) (augment V (a*b-q)) := by
  have h : (a*b-q)-(a*b) ∈ V := by simpa only [sub_sub_cancel_left, neg_mem_iff] using hq
  rw [augment_eq h]
  exact g.gate ha hb

private theorem payPrefix (v : Params) :
    ∃ S, Program initial 2 S ∧ (1:Pol) ∈ S ∧ X ∈ S ∧ quad v ∈ S ∧ quart v ∈ S := by
  have ho : (1 : Pol) ∈ initial := old_mem (Submodule.mem_span_singleton_self _)
  have hx : (X : Pol) ∈ initial := new_mem _ _
  let S := augment initial (quad v)
  have g : Program initial 1 S :=
    Program.start.gate (initial.add_mem hx (payConst ho _)) (initial.add_mem hx (payConst ho _))
  have hq : quad v ∈ S := new_mem initial (quad v) 
  have ho' : (1:Pol) ∈ S := old_mem ho
  have hx' : (X:Pol) ∈ S := old_mem hx
  have affineM (i : Nat) : affine v i ∈ S :=
    S.add_mem (payConst ho' _) (payScale _ hx')
  exact ⟨augment S (quart v),g.gate (S.add_mem hq (affineM 0)) (S.add_mem hq (affineM 1)),
    old_mem ho',old_mem hx',old_mem hq,new_mem S (quart v)⟩

namespace Path17
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p16 v)+(l7 v)) ∈ V6 := (V6.add_mem hp16 hl7)
  have right6 : ((p16 v)+(r7 v)) ∈ V6 := (V6.add_mem hp16 hr7)
  let V7 := augment V6 (p32 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp32 : p32 v ∈ V7 := new_mem V6 (p32 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 16) (old_mem hp16)))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem hp32 hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp24)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 32) (old_mem hp32))) (payScale (v 9 0 56) hp56))⟩
end Path17
namespace Path18
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ))))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((quart v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) hr5)
  let V5 := augment V4 (p16 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp16 : p16 v ∈ V5 := new_mem V4 (p16 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12)))
  have left5 : ((p16 v)+(l6 v)) ∈ V5 := (V5.add_mem hp16 hl6)
  have right5 : ((p16 v)+(r6 v)) ∈ V5 := (V5.add_mem hp16 hr6)
  let V6 := augment V5 (p32 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp32 : p32 v ∈ V6 := new_mem V5 (p32 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (((v 6 0 12)+(v 6 1 12))-(v 7 0 12)) (old_mem (old_mem hp12))))
  have left6 : ((p16 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp16) hl7)
  have right6 : ((p16 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp16) hr7)
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp32
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem (old_mem hp16)))) (payScale (v 8 0 24) hp24))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 16) (old_mem (old_mem hp16))))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem (old_mem hp32) hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem hp24 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 32) (old_mem (old_mem hp32)))) (payScale (v 9 0 56) hp56))⟩
end Path18
namespace Path22
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))) (payScale (v 4 1 4) (old_mem hT)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((p8 v)+(r4 v)) ∈ V3 := (V3.add_mem hp8 hr4)
  let V4 := augment V3 (p16 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp16 : p16 v ∈ V4 := new_mem V3 (p16 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT))))
  have left4 : ((p16 v)+(l5 v)) ∈ V4 := (V4.add_mem hp16 hl5)
  have right4 : ((p8 v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem hp8) hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 16) (old_mem hp16)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 16) (old_mem hp16)))
  have left5 : ((p24 v)+(l6 v)) ∈ V5 := (V5.add_mem hp24 hl6)
  have right5 : ((p24 v)+(r6 v)) ∈ V5 := (V5.add_mem hp24 hr6)
  let V6 := augment V5 (p48 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp48 : p48 v ∈ V6 := new_mem V5 (p48 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 16) (old_mem (old_mem hp16))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale ((((v 6 0 8)+(v 6 1 8))-(v 7 0 8))+(((v 6 0 16)*(v 6 1 16))-((v 7 0 16)*(((v 6 0 16)+(v 6 1 16))-(v 7 0 16))))) (old_mem (old_mem (old_mem hp8))))) (payScale (((v 6 0 16)+(v 6 1 16))-(v 7 0 16)) (old_mem (old_mem hp16))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p24 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp48
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 8 1 24) (old_mem (old_mem hp24))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem (old_mem hp16)))))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 48) (old_mem (old_mem hp48)))) (payScale (v 9 0 56) hp56))⟩
end Path22
namespace Path23
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 16) hp16))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p16 v)+(r7 v)) ∈ V6 := (V6.add_mem hp16 hr7)
  let V7 := augment V6 (p40 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp40 : p40 v ∈ V7 := new_mem V6 (p40 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12)))))
  have left7 : ((p40 v)+(l8 v)) ∈ V7 := (V7.add_mem hp40 hl8)
  have right7 : ((p16 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem hp16) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 40) (old_mem hp40))) (payScale (v 9 0 56) hp56))⟩
end Path23
namespace Path24
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8)))))
  have left6 : ((p16 v)+(l7 v)) ∈ V6 := (V6.add_mem hp16 hl7)
  have right6 : ((p12 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem hp12)) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 16) (old_mem hp16))) (payScale (v 8 1 24) (old_mem (old_mem hp24))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 56) hp56))⟩
end Path24
namespace Path25
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ))))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((quart v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) hr5)
  let V5 := augment V4 (p16 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp16 : p16 v ∈ V5 := new_mem V4 (p16 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p16 v)+(l6 v)) ∈ V5 := (V5.add_mem hp16 hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8)))))
  have left6 : ((p16 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp16) hl7)
  have right6 : ((p12 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem hp12)) hr7)
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem (old_mem hp16)))) (payScale (v 8 0 24) hp24))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 16) (old_mem (old_mem hp16)))) (payScale (v 8 1 24) hp24))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem (old_mem hp28) hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem hp28) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Path25
namespace Path28
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))) (payScale (v 4 1 4) (old_mem hT)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((p8 v)+(r4 v)) ∈ V3 := (V3.add_mem hp8 hr4)
  let V4 := augment V3 (p16 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp16 : p16 v ∈ V4 := new_mem V3 (p16 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ))))
  have left4 : ((p16 v)+(l5 v)) ∈ V4 := (V4.add_mem hp16 hl5)
  have right4 : ((quart v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) hr5)
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 16) (old_mem hp16)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 16) (old_mem hp16)))
  have left5 : ((p20 v)+(l6 v)) ∈ V5 := (V5.add_mem hp20 hl6)
  have right5 : ((p20 v)+(r6 v)) ∈ V5 := (V5.add_mem hp20 hr6)
  let V6 := augment V5 (p40 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp40 : p40 v ∈ V6 := new_mem V5 (p40 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 16) (old_mem (old_mem hp16))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 16) (old_mem (old_mem hp16))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hl7)
  have right6 : ((p20 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hr7)
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp40
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 8 0 20) (old_mem (old_mem hp20)))) (payScale (v 8 0 36) hp36))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8))))))
  have left7 : ((p40 v)+(l8 v)) ∈ V7 := (V7.add_mem (old_mem hp40) hl8)
  have right7 : ((p16 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem (old_mem hp16))) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem (old_mem hp16)))))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 40) (old_mem (old_mem hp40)))) (payScale (v 9 0 56) hp56))⟩
end Path28
namespace Path29
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))) (payScale (v 4 1 4) (old_mem hT)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((p8 v)+(r4 v)) ∈ V3 := (V3.add_mem hp8 hr4)
  let V4 := augment V3 (p16 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp16 : p16 v ∈ V4 := new_mem V3 (p16 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ))))
  have left4 : ((p16 v)+(l5 v)) ∈ V4 := (V4.add_mem hp16 hl5)
  have right4 : ((quart v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) hr5)
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 16) (old_mem hp16)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 16) (old_mem hp16)))
  have left5 : ((p20 v)+(l6 v)) ∈ V5 := (V5.add_mem hp20 hl6)
  have right5 : ((p20 v)+(r6 v)) ∈ V5 := (V5.add_mem hp20 hr6)
  let V6 := augment V5 (p40 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp40 : p40 v ∈ V6 := new_mem V5 (p40 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 16) (old_mem (old_mem hp16))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 16) (old_mem (old_mem hp16))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hl7)
  have right6 : ((p20 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hr7)
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp40
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 8 0 20) (old_mem (old_mem hp20))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 16) (old_mem (old_mem (old_mem hp16)))))
  have left7 : ((p36 v)+(l8 v)) ∈ V7 := (V7.add_mem hp36 hl8)
  have right7 : ((p20 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp20)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem (old_mem hp16)))))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 40) (old_mem (old_mem hp40)))) (payScale (v 9 0 56) hp56))⟩
end Path29
namespace Path30
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT))))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p8 v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem hp8) hr5)
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT)))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p8 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem (old_mem hp8)) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp20
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 16) hp16))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12)))) (payScale (v 7 1 16) hp16))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hl7)
  have right6 : ((p20 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hr7)
  let V7 := augment V6 (p40 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp40 : p40 v ∈ V7 := new_mem V6 (p40 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 20) (old_mem (old_mem hp20))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12)))))
  have left7 : ((p40 v)+(l8 v)) ∈ V7 := (V7.add_mem hp40 hl8)
  have right7 : ((p16 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem hp16) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 40) (old_mem hp40))) (payScale (v 9 0 56) hp56))⟩
end Path30
namespace Path31
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT))))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p8 v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem hp8) hr5)
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT)))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p8 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem (old_mem hp8)) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp20
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 16) hp16))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hl7)
  have right6 : ((p16 v)+(r7 v)) ∈ V6 := (V6.add_mem hp16 hr7)
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 20) (old_mem (old_mem hp20))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 16) (old_mem hp16)))
  have left7 : ((p36 v)+(l8 v)) ∈ V7 := (V7.add_mem hp36 hl8)
  have right7 : ((p20 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp20)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 56) hp56))⟩
end Path31
namespace Path35
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12)))
  have left5 : ((p24 v)+(l6 v)) ∈ V5 := (V5.add_mem hp24 hl6)
  have right5 : ((p24 v)+(r6 v)) ∈ V5 := (V5.add_mem hp24 hr6)
  let V6 := augment V5 (p48 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp48 : p48 v ∈ V6 := new_mem V5 (p48 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p24 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hr7)
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp48
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 24) (old_mem (old_mem hp24)))) (payScale (v 8 0 36) hp36))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))
  have left7 : ((p48 v)+(l8 v)) ∈ V7 := (V7.add_mem (old_mem hp48) hl8)
  have right7 : ((p8 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem (old_mem (old_mem hp8)))) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 48) (old_mem (old_mem hp48)))) (payScale (v 9 0 56) hp56))⟩
end Path35
namespace Path36
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12)))
  have left5 : ((p24 v)+(l6 v)) ∈ V5 := (V5.add_mem hp24 hl6)
  have right5 : ((p24 v)+(r6 v)) ∈ V5 := (V5.add_mem hp24 hr6)
  let V6 := augment V5 (p48 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp48 : p48 v ∈ V6 := new_mem V5 (p48 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (((v 6 0 12)+(v 6 1 12))-(v 7 0 12)) (old_mem (old_mem hp12))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p24 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hr7)
  let V7 := augment V6 (p32 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp48
  have hp32 : p32 v ∈ V7 := new_mem V6 (p32 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12)))))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem hp32 hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp24)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 32) (old_mem hp32))) (payScale (v 9 0 48) (old_mem (old_mem hp48)))) (payScale (v 9 0 56) hp56))⟩
end Path36
namespace Path37
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12)))
  have left5 : ((p24 v)+(l6 v)) ∈ V5 := (V5.add_mem hp24 hl6)
  have right5 : ((p24 v)+(r6 v)) ∈ V5 := (V5.add_mem hp24 hr6)
  let V6 := augment V5 (p48 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp48 : p48 v ∈ V6 := new_mem V5 (p48 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (((v 6 0 8)+(v 6 1 8))-(v 7 0 8)) (old_mem (old_mem (old_mem hp8))))) (payScale (((v 6 0 12)+(v 6 1 12))-(v 7 0 12)) (old_mem (old_mem hp12))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p24 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp48
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 24) (old_mem (old_mem hp24))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 48) (old_mem (old_mem hp48)))) (payScale (v 9 0 56) hp56))⟩
end Path37
namespace Path38
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 20) hp20))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12)))) (payScale (v 7 1 20) hp20))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p24 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hr7)
  let V7 := augment V6 (p48 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp48 : p48 v ∈ V7 := new_mem V6 (p48 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))
  have left7 : ((p48 v)+(l8 v)) ∈ V7 := (V7.add_mem hp48 hl8)
  have right7 : ((p8 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem (old_mem (old_mem hp8)))) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 48) (old_mem hp48))) (payScale (v 9 0 56) hp56))⟩
end Path38
namespace Path39
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 20) hp20))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p20 v)+(r7 v)) ∈ V6 := (V6.add_mem hp20 hr7)
  let V7 := augment V6 (p44 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp44 : p44 v ∈ V7 := new_mem V6 (p44 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8))))))
  have left7 : ((p44 v)+(l8 v)) ∈ V7 := (V7.add_mem hp44 hl8)
  have right7 : ((p12 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem (old_mem hp12))) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 44) (old_mem hp44))) (payScale (v 9 0 56) hp56))⟩
end Path39
namespace Path40
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 20) hp20))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8)))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p12 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem hp12)) hr7)
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12)))))
  have left7 : ((p36 v)+(l8 v)) ∈ V7 := (V7.add_mem hp36 hl8)
  have right7 : ((p20 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem hp20) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 56) hp56))⟩
end Path40
namespace Path41
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 20) hp20))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT))))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((p8 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem (old_mem hp8))) hr7)
  let V7 := augment V6 (p32 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp32 : p32 v ∈ V7 := new_mem V6 (p32 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 20) (old_mem hp20)))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem hp32 hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp24)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 32) (old_mem hp32))) (payScale (v 9 0 56) hp56))⟩
end Path41
namespace Path42
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8)))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem hp20 hl7)
  have right6 : ((p12 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem hp12)) hr7)
  let V7 := augment V6 (p32 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp32 : p32 v ∈ V7 := new_mem V6 (p32 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 20) (old_mem hp20)))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem hp32 hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp24)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 32) (old_mem hp32))) (payScale (v 9 0 56) hp56))⟩
end Path42
namespace Path43
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))) (payScale (v 7 0 20) hp20))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ))))))
  have left6 : ((p24 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp24) hl7)
  have right6 : ((quart v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem (old_mem (old_mem hT)))) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 20) (old_mem hp20))) (payScale (v 8 1 24) (old_mem (old_mem hp24))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 56) hp56))⟩
end Path43
namespace Path44
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p20 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp20 : p20 v ∈ V6 := new_mem V5 (p20 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT))))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem hp20 hl7)
  have right6 : ((p8 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem (old_mem (old_mem hp8))) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem hp20))) (payScale (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 20) (old_mem hp20))) (payScale (v 8 1 24) (old_mem (old_mem hp24))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem hp20)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 56) hp56))⟩
end Path44
namespace Path46
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT))))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p8 v)+(r5 v)) ∈ V4 := (V4.add_mem (old_mem hp8) hr5)
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12)))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12)))
  have left5 : ((p20 v)+(l6 v)) ∈ V5 := (V5.add_mem hp20 hl6)
  have right5 : ((p20 v)+(r6 v)) ∈ V5 := (V5.add_mem hp20 hr6)
  let V6 := augment V5 (p40 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp40 : p40 v ∈ V6 := new_mem V5 (p40 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (((v 6 0 12)+(v 6 1 12))-(v 7 0 12)) (old_mem (old_mem hp12))))
  have left6 : ((p20 v)+(l7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hl7)
  have right6 : ((p20 v)+(r7 v)) ∈ V6 := (V6.add_mem (old_mem hp20) hr7)
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp40
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 20) (old_mem (old_mem hp20))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 20) (old_mem (old_mem hp20))))
  have left7 : ((p28 v)+(l8 v)) ∈ V7 := (V7.add_mem hp28 hl8)
  have right7 : ((p28 v)+(r8 v)) ∈ V7 := (V7.add_mem hp28 hr8)
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 40) (old_mem (old_mem hp40)))) (payScale (v 9 0 56) hp56))⟩
end Path46
namespace Tilt32
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quad v)+(((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))) ∈ V3 := (V3.add_mem (old_mem hQ) (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))))
  let V4 := augment V3 (p8 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp8 : p8 v ∈ V4 := new_mem V3 (p8 v)
  have left4 : ((p8 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp8 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((p8 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp8 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 6) (old_mem hp6))))
  let V5 := augment V4 (p16 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp16 : p16 v ∈ V5 := new_mem V4 (p16 v)
  have left5 : ((p16 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))+((C (v 6 0 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp16 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))) (payScale (v 6 0 8) (old_mem hp8))))
  have right5 : ((p16 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))+((C (v 6 1 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp16 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))) (payScale (v 6 1 8) (old_mem hp8))))
  let V6 := augment V5 (p32 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp32 : p32 v ∈ V6 := new_mem V5 (p32 v)
  have left6 : ((p16 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp16) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 8) (old_mem (old_mem hp8)))))
  have right6 : ((p16 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp16) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 8) (old_mem (old_mem hp8)))))
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp32
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have left7 : ((p32 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 16))*(p16 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp32) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 8 0 16) (old_mem (old_mem hp16)))) (payScale (v 8 0 24) hp24)))
  have right7 : ((p24 v)+((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 16))*(p16 v)))) ∈ V7 := (V7.add_mem hp24 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 8 1 16) (old_mem (old_mem hp16)))))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 9 0 16) (old_mem (old_mem (old_mem hp16))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 32) (old_mem (old_mem hp32)))) (payScale (v 9 0 56) hp56))⟩
end Tilt32
namespace Tilt45
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quart v)+((((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))+((C (v 3 1 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ)))
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have left3 : ((p8 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp8 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have left4 : ((p12 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 8))*(p8 v)))) ∈ V4 := (V4.add_mem hp12 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8))))
  have right4 : ((p12 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 8))*(p8 v)))) ∈ V4 := (V4.add_mem hp12 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 8) (old_mem hp8))))
  let V5 := augment V4 (p24 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have left5 : ((p12 v)+((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 8))*(p8 v)))) ∈ V5 := (V5.add_mem (old_mem hp12) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))))
  have right5 : ((p12 v)+((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C ((((v 5 0 4)+(v 5 1 4))-(v 6 0 4))+(((v 5 0 8)*(v 5 1 8))-((v 6 0 8)*(((v 5 0 8)+(v 5 1 8))-(v 6 0 8))))))*(quart v)))+((C (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)))*(p8 v)))) ∈ V5 := (V5.add_mem (old_mem hp12) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale ((((v 5 0 4)+(v 5 1 4))-(v 6 0 4))+(((v 5 0 8)*(v 5 1 8))-((v 6 0 8)*(((v 5 0 8)+(v 5 1 8))-(v 6 0 8))))) (old_mem (old_mem (old_mem hT))))) (payScale (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)) (old_mem (old_mem hp8)))))
  let V6 := augment V5 (p14 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp24
  have hp14 : p14 v ∈ V6 := new_mem V5 (p14 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 8))*(p8 v)))+((C (v 7 0 12))*(p12 v)))) ∈ V6 := (V6.add_mem hp14 (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 8))*(p8 v)))+((C (v 7 1 12))*(p12 v)))) ∈ V6 := (V6.add_mem hp14 (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12)))))
  let V7 := augment V6 (p28 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp28 : p28 v ∈ V7 := new_mem V6 (p28 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 12))*(p12 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem hp28 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 14) (old_mem hp14))) (payScale (v 8 0 24) (old_mem (old_mem hp24)))))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 12))*(p12 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 24))*(p24 v)))) ∈ V7 := (V7.add_mem hp28 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 14) (old_mem hp14))) (payScale (v 8 1 24) (old_mem (old_mem hp24)))))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 14) (old_mem (old_mem hp14)))) (payScale (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (payScale (v 9 0 28) (old_mem hp28))) (payScale (v 9 0 56) hp56))⟩
end Tilt45
namespace Tilt47
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quart v)+((((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))+((C (v 3 1 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ)))
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have left3 : ((p8 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp8 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p12 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have left4 : ((p12 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 8))*(p8 v)))) ∈ V4 := (V4.add_mem hp12 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8))))
  have right4 : ((quad v)+(((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))) ∈ V4 := (V4.add_mem (old_mem (old_mem hQ)) (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 8))*(p8 v)))+((C (v 6 0 12))*(p12 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 12) (old_mem hp12))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 8))*(p8 v)))+((C (v 6 1 12))*(p12 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 12) (old_mem hp12))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 8))*(p8 v)))+((C (v 7 0 12))*(p12 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 12) (old_mem (old_mem hp12)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 8))*(p8 v)))+((C (v 7 1 12))*(p12 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 12) (old_mem (old_mem hp12)))))
  let V7 := augment V6 (p26 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp26 : p26 v ∈ V7 := new_mem V6 (p26 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 12))*(p12 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 26))*(p26 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 26) hp26)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 12))*(p12 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 26))*(p26 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 26) hp26)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 26) (old_mem hp26))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt47
namespace Tilt48
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quart v)+((((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))+((C (v 3 1 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)) (payScale (v 3 1 2) hQ)))
  let V3 := augment V2 (p8 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have left3 : ((p8 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp8 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quad v)+(((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))) ∈ V3 := (V3.add_mem (old_mem hQ) (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))))
  let V4 := augment V3 (p10 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp10 : p10 v ∈ V4 := new_mem V3 (p10 v)
  have left4 : ((p10 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 8))*(p8 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 8) (old_mem hp8))))
  have right4 : ((quart v)+((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 8))*(p8 v)))+((C (v 6 0 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 8) (old_mem (old_mem hp8)))) (payScale (v 6 0 10) (old_mem hp10))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 8))*(p8 v)))+((C (v 6 1 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 8) (old_mem (old_mem hp8)))) (payScale (v 6 1 10) (old_mem hp10))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 8))*(p8 v)))+((C (v 7 0 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 0 10) (old_mem (old_mem hp10)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 8))*(p8 v)))+((C (v 7 1 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 7 1 10) (old_mem (old_mem hp10)))))
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 10))*(p10 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 0 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 24) hp24)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 10))*(p10 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 8 1 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 24) hp24)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (payScale (v 9 0 10) (old_mem (old_mem (old_mem (old_mem hp10)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt48
namespace Tilt49
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quad v)+(((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))) ∈ V3 := (V3.add_mem (old_mem hQ) (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))))
  let V4 := augment V3 (p8 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp8 : p8 v ∈ V4 := new_mem V3 (p8 v)
  have left4 : ((p8 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp8 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((p6 v)+(((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))) ∈ V4 := (V4.add_mem (old_mem hp6) (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))+((C (v 6 0 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))) (payScale (v 6 0 8) (old_mem hp8))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))+((C (v 6 1 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))) (payScale (v 6 1 8) (old_mem hp8))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 8) (old_mem (old_mem hp8)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 8) (old_mem (old_mem hp8)))))
  let V7 := augment V6 (p22 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp22 : p22 v ∈ V7 := new_mem V6 (p22 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 22))*(p22 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 22) hp22)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 22))*(p22 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 8) (old_mem (old_mem (old_mem hp8))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 22) hp22)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 22) (old_mem hp22))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt49
namespace Tilt52
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p10 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp10 : p10 v ∈ V4 := new_mem V3 (p10 v)
  have left4 : ((p10 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((p10 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 6) (old_mem hp6))))
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have left5 : ((p10 v)+((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))) ∈ V5 := (V5.add_mem (old_mem hp10) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))))
  have right5 : ((p10 v)+((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))) ∈ V5 := (V5.add_mem (old_mem hp10) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))))
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp20
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have left6 : ((p20 v)+((((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 10))*(p10 v)))+((C (v 7 0 16))*(p16 v)))) ∈ V6 := (V6.add_mem (old_mem hp20) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 10) (old_mem (old_mem hp10)))) (payScale (v 7 0 16) hp16)))
  have right6 : ((p20 v)+((((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 10))*(p10 v)))+((C (v 7 1 16))*(p16 v)))) ∈ V6 := (V6.add_mem (old_mem hp20) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 10) (old_mem (old_mem hp10)))) (payScale (v 7 1 16) hp16)))
  let V7 := augment V6 (p40 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp40 : p40 v ∈ V7 := new_mem V6 (p40 v)
  have left7 : ((p40 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 10))*(p10 v)))+((C (v 8 0 16))*(p16 v)))+((C (v 8 0 20))*(p20 v)))) ∈ V7 := (V7.add_mem hp40 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 20) (old_mem (old_mem hp20)))))
  have right7 : ((p16 v)+(((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 10))*(p10 v)))) ∈ V7 := (V7.add_mem (old_mem hp16) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 10) (old_mem (old_mem (old_mem hp10))))))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 10) (old_mem (old_mem (old_mem (old_mem hp10)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 40) (old_mem hp40))) (payScale (v 9 0 56) hp56))⟩
end Tilt52
namespace Tilt53
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p10 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp10 : p10 v ∈ V4 := new_mem V3 (p10 v)
  have left4 : ((p10 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((p10 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 6) (old_mem hp6))))
  let V5 := augment V4 (p20 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp20 : p20 v ∈ V5 := new_mem V4 (p20 v)
  have left5 : ((p10 v)+((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))) ∈ V5 := (V5.add_mem (old_mem hp10) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))))
  have right5 : ((p10 v)+((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))) ∈ V5 := (V5.add_mem (old_mem hp10) (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))))
  let V6 := augment V5 (p16 v)
  have g6 : Program initial 6 V6 := payDrop g5 left5 right5 hp20
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have left6 : ((p20 v)+((((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 10))*(p10 v)))+((C (v 7 0 16))*(p16 v)))) ∈ V6 := (V6.add_mem (old_mem hp20) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 10) (old_mem (old_mem hp10)))) (payScale (v 7 0 16) hp16)))
  have right6 : ((p16 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 10))*(p10 v)))) ∈ V6 := (V6.add_mem hp16 (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 10) (old_mem (old_mem hp10)))))
  let V7 := augment V6 (p36 v)
  have g7 : Program initial 7 V7 := g6.gate left6 right6
  have hp36 : p36 v ∈ V7 := new_mem V6 (p36 v)
  have left7 : ((p36 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 10))*(p10 v)))+((C (v 8 0 16))*(p16 v)))+((C (v 8 0 20))*(p20 v)))) ∈ V7 := (V7.add_mem hp36 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 0 16) (old_mem hp16))) (payScale (v 8 0 20) (old_mem (old_mem hp20)))))
  have right7 : ((p20 v)+((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 10))*(p10 v)))+((C (v 8 1 16))*(p16 v)))) ∈ V7 := (V7.add_mem (old_mem (old_mem hp20)) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 1 16) (old_mem hp16))))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 10) (old_mem (old_mem (old_mem (old_mem hp10)))))) (payScale (v 9 0 16) (old_mem (old_mem hp16)))) (payScale (v 9 0 20) (old_mem (old_mem (old_mem hp20))))) (payScale (v 9 0 36) (old_mem hp36))) (payScale (v 9 0 56) hp56))⟩
end Tilt53
namespace Tilt54
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p10 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp10 : p10 v ∈ V4 := new_mem V3 (p10 v)
  have left4 : ((p10 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((quart v)+((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))+((C (v 6 0 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))) (payScale (v 6 0 10) (old_mem hp10))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))+((C (v 6 1 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))) (payScale (v 6 1 10) (old_mem hp10))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 10) (old_mem (old_mem hp10)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 10) (old_mem (old_mem hp10)))))
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 10))*(p10 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 24) hp24)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 10))*(p10 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 24) hp24)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 10) (old_mem (old_mem (old_mem (old_mem hp10)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt54
namespace Tilt55
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (payScale (v 3 1 0) hO) (payScale (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((X:Pol)+((C (v 4 1 0))*(1:Pol))) ∈ V3 := (V3.add_mem (old_mem hX) (payScale (v 4 1 0) (old_mem hO)))
  let V4 := augment V3 (p7 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp7 : p7 v ∈ V4 := new_mem V3 (p7 v)
  have left4 : ((p7 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp7 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 6) (old_mem hp6))))
  have right4 : ((p7 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp7 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))) (payScale (v 5 1 6) (old_mem hp6))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))+((C (v 6 0 7))*(p7 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 6) (old_mem (old_mem hp6)))) (payScale (v 6 0 7) (old_mem hp7))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))+((C (v 6 1 7))*(p7 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 6) (old_mem (old_mem hp6)))) (payScale (v 6 1 7) (old_mem hp7))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 7))*(p7 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 0 7) (old_mem (old_mem hp7)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 7))*(p7 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (payScale (v 7 1 7) (old_mem (old_mem hp7)))))
  let V7 := augment V6 (p21 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp21 : p21 v ∈ V7 := new_mem V6 (p21 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 7))*(p7 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 21))*(p21 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 0 7) (old_mem (old_mem (old_mem hp7))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 21) hp21)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 7))*(p7 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 21))*(p21 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (payScale (v 8 1 7) (old_mem (old_mem (old_mem hp7))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 21) hp21)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (payScale (v 9 0 7) (old_mem (old_mem (old_mem (old_mem hp7)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 21) (old_mem hp21))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt55
namespace Tilt56
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((X:Pol)+((C (v 3 1 0))*(1:Pol))) ∈ V2 := (V2.add_mem hX (payScale (v 3 1 0) hO))
  let V3 := augment V2 (p5 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp5 : p5 v ∈ V3 := new_mem V2 (p5 v)
  have left3 : ((p5 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp5 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((p5 v)+(((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))+((C (v 4 1 4))*(quart v)))) ∈ V3 := (V3.add_mem hp5 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))) (payScale (v 4 1 4) (old_mem hT))))
  let V4 := augment V3 (p10 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp10 : p10 v ∈ V4 := new_mem V3 (p10 v)
  have left4 : ((p10 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 5))*(p5 v)))) ∈ V4 := (V4.add_mem hp10 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 5) (old_mem hp5))))
  have right4 : ((quart v)+((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))) ∈ V4 := (V4.add_mem (old_mem (old_mem hT)) (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 5))*(p5 v)))+((C (v 6 0 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 5) (old_mem (old_mem hp5)))) (payScale (v 6 0 10) (old_mem hp10))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 5))*(p5 v)))+((C (v 6 1 10))*(p10 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 5) (old_mem (old_mem hp5)))) (payScale (v 6 1 10) (old_mem hp10))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 5))*(p5 v)))+((C (v 7 0 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 5) (old_mem (old_mem (old_mem hp5))))) (payScale (v 7 0 10) (old_mem (old_mem hp10)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 5))*(p5 v)))+((C (v 7 1 10))*(p10 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 5) (old_mem (old_mem (old_mem hp5))))) (payScale (v 7 1 10) (old_mem (old_mem hp10)))))
  let V7 := augment V6 (p24 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 5))*(p5 v)))+((C (v 8 0 10))*(p10 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 5) (old_mem (old_mem (old_mem (old_mem hp5)))))) (payScale (v 8 0 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 24) hp24)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 5))*(p5 v)))+((C (v 8 1 10))*(p10 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 5) (old_mem (old_mem (old_mem (old_mem hp5)))))) (payScale (v 8 1 10) (old_mem (old_mem (old_mem hp10))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 24) hp24)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 5) (old_mem (old_mem (old_mem (old_mem (old_mem hp5))))))) (payScale (v 9 0 10) (old_mem (old_mem (old_mem (old_mem hp10)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 24) (old_mem hp24))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt56
namespace Tilt57
theorem eight_gate_program (v : Params) : ∃ V, Program initial 8 V ∧ output v ∈ V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := payPrefix v
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (payScale (v 3 0 0) hO) (payScale (v 3 0 1) hX)) (payScale (v 3 0 2) hQ)))
  have right2 : ((X:Pol)+((C (v 3 1 0))*(1:Pol))) ∈ V2 := (V2.add_mem hX (payScale (v 3 1 0) hO))
  let V3 := augment V2 (p5 v)
  have g3 : Program initial 3 V3 := g2.gate left2 right2
  have hp5 : p5 v ∈ V3 := new_mem V2 (p5 v)
  have left3 : ((p5 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp5 (V3.add_mem (V3.add_mem (V3.add_mem (payScale (v 4 0 0) (old_mem hO)) (payScale (v 4 0 1) (old_mem hX))) (payScale (v 4 0 2) (old_mem hQ))) (payScale (v 4 0 4) (old_mem hT))))
  have right3 : ((quart v)+((((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))+((C (v 4 1 2))*(quad v)))) ∈ V3 := (V3.add_mem (old_mem hT) (V3.add_mem (V3.add_mem (payScale (v 4 1 0) (old_mem hO)) (payScale (v 4 1 1) (old_mem hX))) (payScale (v 4 1 2) (old_mem hQ))))
  let V4 := augment V3 (p9 v)
  have g4 : Program initial 4 V4 := g3.gate left3 right3
  have hp9 : p9 v ∈ V4 := new_mem V3 (p9 v)
  have left4 : ((p9 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 5))*(p5 v)))) ∈ V4 := (V4.add_mem hp9 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 0 0) (old_mem (old_mem hO))) (payScale (v 5 0 1) (old_mem (old_mem hX)))) (payScale (v 5 0 2) (old_mem (old_mem hQ)))) (payScale (v 5 0 4) (old_mem (old_mem hT)))) (payScale (v 5 0 5) (old_mem hp5))))
  have right4 : ((p5 v)+(((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))) ∈ V4 := (V4.add_mem (old_mem hp5) (V4.add_mem (V4.add_mem (V4.add_mem (payScale (v 5 1 0) (old_mem (old_mem hO))) (payScale (v 5 1 1) (old_mem (old_mem hX)))) (payScale (v 5 1 2) (old_mem (old_mem hQ)))) (payScale (v 5 1 4) (old_mem (old_mem hT)))))
  let V5 := augment V4 (p14 v)
  have g5 : Program initial 5 V5 := g4.gate left4 right4
  have hp14 : p14 v ∈ V5 := new_mem V4 (p14 v)
  have left5 : ((p14 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 5))*(p5 v)))+((C (v 6 0 9))*(p9 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 0 5) (old_mem (old_mem hp5)))) (payScale (v 6 0 9) (old_mem hp9))))
  have right5 : ((p14 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 5))*(p5 v)))+((C (v 6 1 9))*(p9 v)))) ∈ V5 := (V5.add_mem hp14 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (payScale (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (payScale (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (payScale (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (payScale (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (payScale (v 6 1 5) (old_mem (old_mem hp5)))) (payScale (v 6 1 9) (old_mem hp9))))
  let V6 := augment V5 (p28 v)
  have g6 : Program initial 6 V6 := g5.gate left5 right5
  have hp28 : p28 v ∈ V6 := new_mem V5 (p28 v)
  have left6 : ((p14 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 5))*(p5 v)))+((C (v 7 0 9))*(p9 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 0 5) (old_mem (old_mem (old_mem hp5))))) (payScale (v 7 0 9) (old_mem (old_mem hp9)))))
  have right6 : ((p14 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 5))*(p5 v)))+((C (v 7 1 9))*(p9 v)))) ∈ V6 := (V6.add_mem (old_mem hp14) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (payScale (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (payScale (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (payScale (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (payScale (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (payScale (v 7 1 5) (old_mem (old_mem (old_mem hp5))))) (payScale (v 7 1 9) (old_mem (old_mem hp9)))))
  let V7 := augment V6 (p23 v)
  have g7 : Program initial 7 V7 := payDrop g6 left6 right6 hp28
  have hp23 : p23 v ∈ V7 := new_mem V6 (p23 v)
  have left7 : ((p28 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 5))*(p5 v)))+((C (v 8 0 9))*(p9 v)))+((C (v 8 0 14))*(p14 v)))+((C (v 8 0 23))*(p23 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 0 5) (old_mem (old_mem (old_mem (old_mem hp5)))))) (payScale (v 8 0 9) (old_mem (old_mem (old_mem hp9))))) (payScale (v 8 0 14) (old_mem (old_mem hp14)))) (payScale (v 8 0 23) hp23)))
  have right7 : ((p28 v)+(((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 5))*(p5 v)))+((C (v 8 1 9))*(p9 v)))+((C (v 8 1 14))*(p14 v)))+((C (v 8 1 23))*(p23 v)))) ∈ V7 := (V7.add_mem (old_mem hp28) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (payScale (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (payScale (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (payScale (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (payScale (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (payScale (v 8 1 5) (old_mem (old_mem (old_mem (old_mem hp5)))))) (payScale (v 8 1 9) (old_mem (old_mem (old_mem hp9))))) (payScale (v 8 1 14) (old_mem (old_mem hp14)))) (payScale (v 8 1 23) hp23)))
  let V8 := augment V7 (p56 v)
  have g8 : Program initial 8 V8 := g7.gate left7 right7
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (payScale (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (payScale (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (payScale (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (payScale (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (payScale (v 9 0 5) (old_mem (old_mem (old_mem (old_mem (old_mem hp5))))))) (payScale (v 9 0 9) (old_mem (old_mem (old_mem (old_mem hp9)))))) (payScale (v 9 0 14) (old_mem (old_mem (old_mem hp14))))) (payScale (v 9 0 23) (old_mem hp23))) (payScale (v 9 0 28) (old_mem (old_mem hp28)))) (payScale (v 9 0 56) hp56))⟩
end Tilt57
theorem horizontal_eight_gate_program (i : HLabel) (v : Params) : ∃ V, Program initial 8 V ∧ horizontalOutput i v ∈ V := by
  cases i with
  | h17 => exact Path17.eight_gate_program v
  | h18 => exact Path18.eight_gate_program v
  | h22 => exact Path22.eight_gate_program v
  | h23 => exact Path23.eight_gate_program v
  | h24 => exact Path24.eight_gate_program v
  | h25 => exact Path25.eight_gate_program v
  | h28 => exact Path28.eight_gate_program v
  | h29 => exact Path29.eight_gate_program v
  | h30 => exact Path30.eight_gate_program v
  | h31 => exact Path31.eight_gate_program v
  | h35 => exact Path35.eight_gate_program v
  | h36 => exact Path36.eight_gate_program v
  | h37 => exact Path37.eight_gate_program v
  | h38 => exact Path38.eight_gate_program v
  | h39 => exact Path39.eight_gate_program v
  | h40 => exact Path40.eight_gate_program v
  | h41 => exact Path41.eight_gate_program v
  | h42 => exact Path42.eight_gate_program v
  | h43 => exact Path43.eight_gate_program v
  | h44 => exact Path44.eight_gate_program v
  | h46 => exact Path46.eight_gate_program v
#print axioms horizontal_eight_gate_program
theorem tilted_eight_gate_program (i : TLabel) (v : Params) : ∃ V, Program initial 8 V ∧ tiltedOutput i v ∈ V := by
  cases i with
  | t32 => exact Tilt32.eight_gate_program v
  | t45 => exact Tilt45.eight_gate_program v
  | t47 => exact Tilt47.eight_gate_program v
  | t48 => exact Tilt48.eight_gate_program v
  | t49 => exact Tilt49.eight_gate_program v
  | t52 => exact Tilt52.eight_gate_program v
  | t53 => exact Tilt53.eight_gate_program v
  | t54 => exact Tilt54.eight_gate_program v
  | t55 => exact Tilt55.eight_gate_program v
  | t56 => exact Tilt56.eight_gate_program v
  | t57 => exact Tilt57.eight_gate_program v
#print axioms tilted_eight_gate_program
end
end MF25.ChapterSix.HistoryJets
end

-- GateWordPrefix.lean
section
namespace MF25.ChapterSix.PhysicalWord
open Polynomial StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section
private theorem affine_degree {f:ℝ[X]} {a b:ℝ} (ha:a≠0) (hf:0<f.natDegree) :
    (C a*f+C b).natDegree=f.natDegree := by
  have h : (C b).natDegree < (C a*f).natDegree := by rw [natDegree_C,natDegree_C_mul ha];exact hf
  rw [natDegree_add_eq_left_of_natDegree_lt h,natDegree_C_mul ha]
theorem gate_as_written {l:GateWord} {V:Reg} {p q w:ℝ[X]} {a b z:ℕ}
    (hh:GateHistory l V) (hp:p∈V) (hq:q∈V) (da:p.natDegree=a) (db:q.natDegree=b)
    (ord:b≤a) (hz:z∉gatePivots l) (zpos:0<z) (dw:w.natDegree=z)
    (eq:augment V (p*q)=augment V w) : GateHistory ((a,b,z)::l) (augment V w) := by
  have hv1 := program_contains hh.program initial_one
  obtain ⟨e,_,gr,_⟩ := hh.funded
  have nz : w≠0 := by intro e;rw [e,natDegree_zero] at dw;omega
  have wm : w∉V := fun h=>hz (dw ▸ gr.shape w h nz)
  have hn : p*q∉V := by
    intro h;apply wm
    have ww : w∈augment V (p*q) := eq.symm ▸ new_mem V w
    exact (augment_le le_rfl h) ww
  obtain ⟨pt,qt⟩ := positive_operand hp hq hn
  obtain ⟨f,hf,A,B,hA,ef⟩ := clean_factor hv1 hp pt
  obtain ⟨g,hg,C',D,hC,eg⟩ := clean_factor hv1 hq qt
  have df : f.natDegree=a := by rwa [ef,affine_degree hA hf.positive] at da
  have dg : g.natDegree=b := by rwa [eg,affine_degree hC hg.positive] at db
  have hm : p*q-C (A*C')*(f*g)∈V := by
    convert V.add_mem (V.add_mem (mul_C_mem (A*D) hf.mem)
      (mul_C_mem (B*C') hg.mem)) (constant_in hv1 (B*D)) using 1
    rw [ef,eg,map_mul,map_mul,map_mul,map_mul];ring
  have eq₂ := (augment_eq hm).trans (augment_scale V (mul_ne_zero hA hC) _)
  have fg : f*g∉V := by
    intro h;exact hn (by simpa only [sub_add_cancel] using V.add_mem hm (mul_C_mem (A*C') h))
  obtain ⟨k,move,pay⟩ := hh.funded.step hh.program hf hg (by omega) fg
  rw [df,dg] at move pay
  obtain ⟨e',s,r,hr,hc⟩ := pay
  have own : w∈augment V (f*g) := (eq.symm.trans eq₂) ▸ new_mem V w
  have zk := r.shape w own nz
  rw [dw] at zk
  obtain rfl := (Finset.mem_insert.mp zk).resolve_right hz
  exact (eq₂.symm.trans eq) ▸ (GateHistory.push hh hf hg df dg fg move ⟨e',s,r,hr,hc⟩)
theorem raw_as_written {l:GateWord} {V:Reg} {p q w old:ℝ[X]} {a b z:ℕ}
    (hh:GateHistory l V) (hp:p∈V) (hq:q∈V) (da:p.natDegree=a) (db:q.natDegree=b)
    (ord:b≤a) (hz:z∉gatePivots l) (zpos:0<z) (dw:w.natDegree=z)
    (ho:old∈V) (hew:w=p*q-old) : GateHistory ((a,b,z)::l) (augment V w) := by
  apply gate_as_written hh hp hq da db ord hz zpos dw
  apply augment_eq
  rw [hew,sub_sub_cancel]
  exact ho
theorem lower_add {a m:ℕ} {p q:ℝ[X]} (hp:p.natDegree=a) (hq:q.natDegree≤m) (hm:m<a) :
    (p+q).natDegree=a := (natDegree_add_eq_left_of_natDegree_lt (hp.symm ▸ hq.trans_lt hm)).trans hp
#print axioms raw_as_written
end
end MF25.ChapterSix.PhysicalWord

namespace MF25.ChapterSix.HistoryJets
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord
noncomputable section
theorem wordPrefix (v:Params) (d2:(quad v).natDegree=2) (d4:(quart v).natDegree=4) :
    ∃ V,GateHistory [(2,2,4),(1,1,2)] V ∧ (1:Pol)∈V ∧ X∈V ∧ quad v∈V ∧ quart v∈V := by
  have ho := initial_one
  have hx := initial_X
  let S := augment initial (quad v)
  have dq (i : ℕ) : (X+C (v 1 i 0)).natDegree=1 :=
    lower_add natDegree_X (show (C (v 1 i 0)).natDegree ≤ 0 by rw [natDegree_C]) (by decide)
  have a : GateHistory [(1,1,2)] S :=
    gate_as_written GateHistory.start (initial.add_mem hx (constant_in ho _)) (initial.add_mem hx (constant_in ho _))
      (dq 0) (dq 1) (by decide) (by decide) (by decide) d2 rfl
  have hO : (1:Pol)∈S := old_mem ho
  have hX : (X:Pol)∈S := old_mem hx
  have hQ : quad v∈S := new_mem _ _
  have am (i:ℕ) : affine v i∈S := S.add_mem (constant_in hO _) (mul_C_mem _ hX)
  have d (i:ℕ) : (quad v+affine v i).natDegree=2 := lower_add d2 (affine_cap v i) (by decide)
  have h : GateHistory [(2,2,4),(1,1,2)] (augment S (quart v)) :=
    gate_as_written a (S.add_mem hQ (am 0)) (S.add_mem hQ (am 1))
      (d 0) (d 1) (by decide) (by decide) (by decide) d4 rfl
  exact ⟨_,h,old_mem hO,old_mem hX,old_mem hQ,new_mem _ _⟩
end
end MF25.ChapterSix.HistoryJets
end
