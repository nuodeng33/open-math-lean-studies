module
public import Hist56.RegisterPrefix

@[expose] public section

-- StrictPaths0.lean
section
namespace MF25.ChapterSix.HistoryJets.Path17
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord
noncomputable section
set_option maxRecDepth 32768
def strictWord : GateWord := [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)]
theorem exact_gate_history (v:Params) (d2:(quad v).natDegree=2) (d4:(quart v).natDegree=4) (d8:(p8 v).natDegree=8) (d12:(p12 v).natDegree=12) (d24:(p24 v).natDegree=24) (d16:(p16 v).natDegree=16) (d32:(p32 v).natDegree=32) (d56:(p56 v).natDegree=56) : ∃ V,GateHistory strictWord V ∧ output v∈V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := wordPrefix v d2 d4
  have hl3 : l3 v ∈ V2 := (V2.add_mem (V2.add_mem (mul_C_mem (v 3 0 0) hO) (mul_C_mem (v 3 0 1) hX)) (mul_C_mem (v 3 0 2) hQ))
  have hr3 : r3 v ∈ V2 := (V2.add_mem (V2.add_mem (mul_C_mem (v 3 1 0) hO) (mul_C_mem (v 3 1 1) hX)) (mul_C_mem (v 3 1 2) hQ))
  have left2 : ((quart v)+(l3 v)) ∈ V2 := (V2.add_mem hT hl3)
  have right2 : ((quart v)+(r3 v)) ∈ V2 := (V2.add_mem hT hr3)
  let V3 := augment V2 (p8 v)
  have g3 : GateHistory [(4,4,8),(2,2,4),(1,1,2)] V3 := gate_as_written g2 left2 right2 (lower_add d4 (cl3 v) (by decide)) (lower_add d4 (cr3 v) (by decide)) (by decide) (by decide) (by decide) d8 rfl
  have hp8 : p8 v ∈ V3 := new_mem V2 (p8 v)
  have hl4 : l4 v ∈ V3 := (V3.add_mem (V3.add_mem (V3.add_mem (mul_C_mem (v 4 0 0) (old_mem hO)) (mul_C_mem (v 4 0 1) (old_mem hX))) (mul_C_mem (v 4 0 2) (old_mem hQ))) (mul_C_mem (v 4 0 4) (old_mem hT)))
  have hr4 : r4 v ∈ V3 := (V3.add_mem (V3.add_mem (mul_C_mem (v 4 1 0) (old_mem hO)) (mul_C_mem (v 4 1 1) (old_mem hX))) (mul_C_mem (v 4 1 2) (old_mem hQ)))
  have left3 : ((p8 v)+(l4 v)) ∈ V3 := (V3.add_mem hp8 hl4)
  have right3 : ((quart v)+(r4 v)) ∈ V3 := (V3.add_mem (old_mem hT) hr4)
  let V4 := augment V3 (p12 v)
  have g4 : GateHistory [(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V4 := gate_as_written g3 left3 right3 (lower_add d8 (jl4 v).cap (by decide)) (lower_add d4 (cr4 v) (by decide)) (by decide) (by decide) (by decide) d12 rfl
  have hp12 : p12 v ∈ V4 := new_mem V3 (p12 v)
  have hl5 : l5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (mul_C_mem (v 5 0 0) (old_mem (old_mem hO))) (mul_C_mem (v 5 0 1) (old_mem (old_mem hX)))) (mul_C_mem (v 5 0 2) (old_mem (old_mem hQ)))) (mul_C_mem (v 5 0 4) (old_mem (old_mem hT)))) (mul_C_mem (v 5 0 8) (old_mem hp8)))
  have hr5 : r5 v ∈ V4 := (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (mul_C_mem (v 5 1 0) (old_mem (old_mem hO))) (mul_C_mem (v 5 1 1) (old_mem (old_mem hX)))) (mul_C_mem (v 5 1 2) (old_mem (old_mem hQ)))) (mul_C_mem (v 5 1 4) (old_mem (old_mem hT)))) (mul_C_mem (v 5 1 8) (old_mem hp8)))
  have left4 : ((p12 v)+(l5 v)) ∈ V4 := (V4.add_mem hp12 hl5)
  have right4 : ((p12 v)+(r5 v)) ∈ V4 := (V4.add_mem hp12 hr5)
  let V5 := augment V4 (p24 v)
  have g5 : GateHistory [(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V5 := gate_as_written g4 left4 right4 (lower_add d12 (jl5 v).cap (by decide)) (lower_add d12 (jr5 v).cap (by decide)) (by decide) (by decide) (by decide) d24 rfl
  have hp24 : p24 v ∈ V5 := new_mem V4 (p24 v)
  have hl6 : l6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (mul_C_mem (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (mul_C_mem (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (mul_C_mem (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (mul_C_mem (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (mul_C_mem (v 6 0 8) (old_mem (old_mem hp8))))
  have hr6 : r6 v ∈ V5 := (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (mul_C_mem (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (mul_C_mem (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (mul_C_mem (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (mul_C_mem (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (mul_C_mem (((v 5 0 8)+(v 5 1 8))-(v 6 0 8)) (old_mem (old_mem hp8))))
  have left5 : ((p12 v)+(l6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hl6)
  have right5 : ((p12 v)+(r6 v)) ∈ V5 := (V5.add_mem (old_mem hp12) hr6)
  let V6 := augment V5 (p16 v)
  have g6 : GateHistory [(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V6 := raw_as_written g5 left5 right5 (lower_add d12 (jl6 v).cap (by decide)) (lower_add d12 (jr6 v).cap (by decide)) (by decide) (by decide) (by decide) d16 hp24 rfl
  have hp16 : p16 v ∈ V6 := new_mem V5 (p16 v)
  have hl7 : l7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (mul_C_mem (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (mul_C_mem (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (mul_C_mem (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (mul_C_mem (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (mul_C_mem (v 7 0 8) (old_mem (old_mem (old_mem hp8))))) (mul_C_mem (v 7 0 12) (old_mem (old_mem hp12))))
  have hr7 : r7 v ∈ V6 := (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (mul_C_mem (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (mul_C_mem (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (mul_C_mem (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (mul_C_mem (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (mul_C_mem (v 7 1 8) (old_mem (old_mem (old_mem hp8))))) (mul_C_mem (v 7 1 12) (old_mem (old_mem hp12))))
  have left6 : ((p16 v)+(l7 v)) ∈ V6 := (V6.add_mem hp16 hl7)
  have right6 : ((p16 v)+(r7 v)) ∈ V6 := (V6.add_mem hp16 hr7)
  let V7 := augment V6 (p32 v)
  have g7 : GateHistory [(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V7 := gate_as_written g6 left6 right6 (lower_add d16 (jl7 v).cap (by decide)) (lower_add d16 (jr7 v).cap (by decide)) (by decide) (by decide) (by decide) d32 rfl
  have hp32 : p32 v ∈ V7 := new_mem V6 (p32 v)
  have hl8 : l8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (mul_C_mem (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (mul_C_mem (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (mul_C_mem (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (mul_C_mem (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (mul_C_mem (v 8 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (mul_C_mem (v 8 0 12) (old_mem (old_mem (old_mem hp12))))) (mul_C_mem (v 8 0 16) (old_mem hp16))) (mul_C_mem (v 8 0 24) (old_mem (old_mem hp24))))
  have hr8 : r8 v ∈ V7 := (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (mul_C_mem (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (mul_C_mem (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (mul_C_mem (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (mul_C_mem (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (mul_C_mem (v 8 1 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (mul_C_mem (v 8 1 12) (old_mem (old_mem (old_mem hp12))))) (mul_C_mem (v 8 1 16) (old_mem hp16)))
  have left7 : ((p32 v)+(l8 v)) ∈ V7 := (V7.add_mem hp32 hl8)
  have right7 : ((p24 v)+(r8 v)) ∈ V7 := (V7.add_mem (old_mem (old_mem hp24)) hr8)
  let V8 := augment V7 (p56 v)
  have g8 : GateHistory [(32,24,56),(16,16,32),(12,12,16),(12,12,24),(8,4,12),(4,4,8),(2,2,4),(1,1,2)] V8 := gate_as_written g7 left7 right7 (lower_add d32 (jl8 v).cap (by decide)) (lower_add d24 (jr8 v).cap (by decide)) (by decide) (by decide) (by decide) d56 rfl
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (mul_C_mem (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (mul_C_mem (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (mul_C_mem (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (mul_C_mem (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (mul_C_mem (v 9 0 8) (old_mem (old_mem (old_mem (old_mem (old_mem hp8))))))) (mul_C_mem (v 9 0 12) (old_mem (old_mem (old_mem (old_mem hp12)))))) (mul_C_mem (v 9 0 16) (old_mem (old_mem hp16)))) (mul_C_mem (v 9 0 24) (old_mem (old_mem (old_mem hp24))))) (mul_C_mem (v 9 0 32) (old_mem hp32))) (mul_C_mem (v 9 0 56) hp56))⟩

#print axioms exact_gate_history
end
end MF25.ChapterSix.HistoryJets.Path17

namespace MF25.ChapterSix.HistoryJets.Tilt32
open Set Polynomial StructureCompetition.PencilSelection MF25.ChapterSix.PhysicalWord
noncomputable section
set_option maxRecDepth 32768
def strictWord : GateWord := [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)]
theorem exact_gate_history (v:Params) (d2:(quad v).natDegree=2) (d4:(quart v).natDegree=4) (d6:(p6 v).natDegree=6) (d8:(p8 v).natDegree=8) (d16:(p16 v).natDegree=16) (d32:(p32 v).natDegree=32) (d24:(p24 v).natDegree=24) (d56:(p56 v).natDegree=56) : ∃ V,GateHistory strictWord V ∧ output v∈V := by
  obtain ⟨V2,g2,hO,hX,hQ,hT⟩ := wordPrefix v d2 d4
  have left2 : ((quart v)+((((C (v 3 0 0))*(1:Pol))+((C (v 3 0 1))*(X:Pol)))+((C (v 3 0 2))*(quad v)))) ∈ V2 := (V2.add_mem hT (V2.add_mem (V2.add_mem (mul_C_mem (v 3 0 0) hO) (mul_C_mem (v 3 0 1) hX)) (mul_C_mem (v 3 0 2) hQ)))
  have right2 : ((quad v)+(((C (v 3 1 0))*(1:Pol))+((C (v 3 1 1))*(X:Pol)))) ∈ V2 := (V2.add_mem hQ (V2.add_mem (mul_C_mem (v 3 1 0) hO) (mul_C_mem (v 3 1 1) hX)))
  let V3 := augment V2 (p6 v)
  have g3 : GateHistory [(4,2,6),(2,2,4),(1,1,2)] V3 := gate_as_written g2 left2 right2 (lower_add (m:=3) d4 (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (by decide)) (lower_add (m:=1) d2 (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d6 rfl
  have hp6 : p6 v ∈ V3 := new_mem V2 (p6 v)
  have left3 : ((p6 v)+(((((C (v 4 0 0))*(1:Pol))+((C (v 4 0 1))*(X:Pol)))+((C (v 4 0 2))*(quad v)))+((C (v 4 0 4))*(quart v)))) ∈ V3 := (V3.add_mem hp6 (V3.add_mem (V3.add_mem (V3.add_mem (mul_C_mem (v 4 0 0) (old_mem hO)) (mul_C_mem (v 4 0 1) (old_mem hX))) (mul_C_mem (v 4 0 2) (old_mem hQ))) (mul_C_mem (v 4 0 4) (old_mem hT))))
  have right3 : ((quad v)+(((C (v 4 1 0))*(1:Pol))+((C (v 4 1 1))*(X:Pol)))) ∈ V3 := (V3.add_mem (old_mem hQ) (V3.add_mem (mul_C_mem (v 4 1 0) (old_mem hO)) (mul_C_mem (v 4 1 1) (old_mem hX))))
  let V4 := augment V3 (p8 v)
  have g4 : GateHistory [(6,2,8),(4,2,6),(2,2,4),(1,1,2)] V4 := gate_as_written g3 left3 right3 (lower_add (m:=5) d6 (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (by decide)) (lower_add (m:=1) d2 (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d8 rfl
  have hp8 : p8 v ∈ V4 := new_mem V3 (p8 v)
  have left4 : ((p8 v)+((((((C (v 5 0 0))*(1:Pol))+((C (v 5 0 1))*(X:Pol)))+((C (v 5 0 2))*(quad v)))+((C (v 5 0 4))*(quart v)))+((C (v 5 0 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp8 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (mul_C_mem (v 5 0 0) (old_mem (old_mem hO))) (mul_C_mem (v 5 0 1) (old_mem (old_mem hX)))) (mul_C_mem (v 5 0 2) (old_mem (old_mem hQ)))) (mul_C_mem (v 5 0 4) (old_mem (old_mem hT)))) (mul_C_mem (v 5 0 6) (old_mem hp6))))
  have right4 : ((p8 v)+((((((C (v 5 1 0))*(1:Pol))+((C (v 5 1 1))*(X:Pol)))+((C (v 5 1 2))*(quad v)))+((C (v 5 1 4))*(quart v)))+((C (v 5 1 6))*(p6 v)))) ∈ V4 := (V4.add_mem hp8 (V4.add_mem (V4.add_mem (V4.add_mem (V4.add_mem (mul_C_mem (v 5 1 0) (old_mem (old_mem hO))) (mul_C_mem (v 5 1 1) (old_mem (old_mem hX)))) (mul_C_mem (v 5 1 2) (old_mem (old_mem hQ)))) (mul_C_mem (v 5 1 4) (old_mem (old_mem hT)))) (mul_C_mem (v 5 1 6) (old_mem hp6))))
  let V5 := augment V4 (p16 v)
  have g5 : GateHistory [(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] V5 := gate_as_written g4 left4 right4 (lower_add (m:=7) d8 (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (by decide)) (lower_add (m:=7) d8 (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d16 rfl
  have hp16 : p16 v ∈ V5 := new_mem V4 (p16 v)
  have left5 : ((p16 v)+(((((((C (v 6 0 0))*(1:Pol))+((C (v 6 0 1))*(X:Pol)))+((C (v 6 0 2))*(quad v)))+((C (v 6 0 4))*(quart v)))+((C (v 6 0 6))*(p6 v)))+((C (v 6 0 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp16 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (mul_C_mem (v 6 0 0) (old_mem (old_mem (old_mem hO)))) (mul_C_mem (v 6 0 1) (old_mem (old_mem (old_mem hX))))) (mul_C_mem (v 6 0 2) (old_mem (old_mem (old_mem hQ))))) (mul_C_mem (v 6 0 4) (old_mem (old_mem (old_mem hT))))) (mul_C_mem (v 6 0 6) (old_mem (old_mem hp6)))) (mul_C_mem (v 6 0 8) (old_mem hp8))))
  have right5 : ((p16 v)+(((((((C (v 6 1 0))*(1:Pol))+((C (v 6 1 1))*(X:Pol)))+((C (v 6 1 2))*(quad v)))+((C (v 6 1 4))*(quart v)))+((C (v 6 1 6))*(p6 v)))+((C (v 6 1 8))*(p8 v)))) ∈ V5 := (V5.add_mem hp16 (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (V5.add_mem (mul_C_mem (v 6 1 0) (old_mem (old_mem (old_mem hO)))) (mul_C_mem (v 6 1 1) (old_mem (old_mem (old_mem hX))))) (mul_C_mem (v 6 1 2) (old_mem (old_mem (old_mem hQ))))) (mul_C_mem (v 6 1 4) (old_mem (old_mem (old_mem hT))))) (mul_C_mem (v 6 1 6) (old_mem (old_mem hp6)))) (mul_C_mem (v 6 1 8) (old_mem hp8))))
  let V6 := augment V5 (p32 v)
  have g6 : GateHistory [(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] V6 := gate_as_written g5 left5 right5 (lower_add (m:=15) d16 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (by decide)) (lower_add (m:=15) d16 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d32 rfl
  have hp32 : p32 v ∈ V6 := new_mem V5 (p32 v)
  have left6 : ((p16 v)+(((((((C (v 7 0 0))*(1:Pol))+((C (v 7 0 1))*(X:Pol)))+((C (v 7 0 2))*(quad v)))+((C (v 7 0 4))*(quart v)))+((C (v 7 0 6))*(p6 v)))+((C (v 7 0 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp16) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (mul_C_mem (v 7 0 0) (old_mem (old_mem (old_mem (old_mem hO))))) (mul_C_mem (v 7 0 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (mul_C_mem (v 7 0 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (mul_C_mem (v 7 0 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (mul_C_mem (v 7 0 6) (old_mem (old_mem (old_mem hp6))))) (mul_C_mem (v 7 0 8) (old_mem (old_mem hp8)))))
  have right6 : ((p16 v)+(((((((C (v 7 1 0))*(1:Pol))+((C (v 7 1 1))*(X:Pol)))+((C (v 7 1 2))*(quad v)))+((C (v 7 1 4))*(quart v)))+((C (v 7 1 6))*(p6 v)))+((C (v 7 1 8))*(p8 v)))) ∈ V6 := (V6.add_mem (old_mem hp16) (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (V6.add_mem (mul_C_mem (v 7 1 0) (old_mem (old_mem (old_mem (old_mem hO))))) (mul_C_mem (v 7 1 1) (old_mem (old_mem (old_mem (old_mem hX)))))) (mul_C_mem (v 7 1 2) (old_mem (old_mem (old_mem (old_mem hQ)))))) (mul_C_mem (v 7 1 4) (old_mem (old_mem (old_mem (old_mem hT)))))) (mul_C_mem (v 7 1 6) (old_mem (old_mem (old_mem hp6))))) (mul_C_mem (v 7 1 8) (old_mem (old_mem hp8)))))
  let V7 := augment V6 (p24 v)
  have g7 : GateHistory [(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] V7 := raw_as_written g6 left6 right6 (lower_add (m:=15) d16 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (by decide)) (lower_add (m:=15) d16 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d24 hp32 rfl
  have hp24 : p24 v ∈ V7 := new_mem V6 (p24 v)
  have left7 : ((p32 v)+(((((((((C (v 8 0 0))*(1:Pol))+((C (v 8 0 1))*(X:Pol)))+((C (v 8 0 2))*(quad v)))+((C (v 8 0 4))*(quart v)))+((C (v 8 0 6))*(p6 v)))+((C (v 8 0 8))*(p8 v)))+((C (v 8 0 16))*(p16 v)))+((C (v 8 0 24))*(p24 v)))) ∈ V7 := (V7.add_mem (old_mem hp32) (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (mul_C_mem (v 8 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (mul_C_mem (v 8 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (mul_C_mem (v 8 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (mul_C_mem (v 8 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (mul_C_mem (v 8 0 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (mul_C_mem (v 8 0 8) (old_mem (old_mem (old_mem hp8))))) (mul_C_mem (v 8 0 16) (old_mem (old_mem hp16)))) (mul_C_mem (v 8 0 24) hp24)))
  have right7 : ((p24 v)+((((((((C (v 8 1 0))*(1:Pol))+((C (v 8 1 1))*(X:Pol)))+((C (v 8 1 2))*(quad v)))+((C (v 8 1 4))*(quart v)))+((C (v 8 1 6))*(p6 v)))+((C (v 8 1 8))*(p8 v)))+((C (v 8 1 16))*(p16 v)))) ∈ V7 := (V7.add_mem hp24 (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (V7.add_mem (mul_C_mem (v 8 1 0) (old_mem (old_mem (old_mem (old_mem (old_mem hO)))))) (mul_C_mem (v 8 1 1) (old_mem (old_mem (old_mem (old_mem (old_mem hX))))))) (mul_C_mem (v 8 1 2) (old_mem (old_mem (old_mem (old_mem (old_mem hQ))))))) (mul_C_mem (v 8 1 4) (old_mem (old_mem (old_mem (old_mem (old_mem hT))))))) (mul_C_mem (v 8 1 6) (old_mem (old_mem (old_mem (old_mem hp6)))))) (mul_C_mem (v 8 1 8) (old_mem (old_mem (old_mem hp8))))) (mul_C_mem (v 8 1 16) (old_mem (old_mem hp16)))))
  let V8 := augment V7 (p56 v)
  have g8 : GateHistory [(32,24,56),(16,16,24),(16,16,32),(8,8,16),(6,2,8),(4,2,6),(2,2,4),(1,1,2)] V8 := gate_as_written g7 left7 right7 (lower_add (m:=31) d32 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (cap_scale _ (d16.le.trans (by decide)))) (cap_scale _ (d24.le.trans (by decide)))) (by decide)) (lower_add (m:=23) d24 (cap_add (cap_add (cap_add (cap_add (cap_add (cap_add (cap_scale _ (by simp)) (cap_scale _ (natDegree_X.le.trans (by decide)))) (cap_scale _ (d2.le.trans (by decide)))) (cap_scale _ (d4.le.trans (by decide)))) (cap_scale _ (d6.le.trans (by decide)))) (cap_scale _ (d8.le.trans (by decide)))) (cap_scale _ (d16.le.trans (by decide)))) (by decide)) (by decide) (by decide) (by decide) d56 rfl
  have hp56 : p56 v ∈ V8 := new_mem V7 (p56 v)
  exact ⟨V8, g8, (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (V8.add_mem (mul_C_mem (v 9 0 0) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hO))))))) (mul_C_mem (v 9 0 1) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hX)))))))) (mul_C_mem (v 9 0 2) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hQ)))))))) (mul_C_mem (v 9 0 4) (old_mem (old_mem (old_mem (old_mem (old_mem (old_mem hT)))))))) (mul_C_mem (v 9 0 6) (old_mem (old_mem (old_mem (old_mem (old_mem hp6))))))) (mul_C_mem (v 9 0 8) (old_mem (old_mem (old_mem (old_mem hp8)))))) (mul_C_mem (v 9 0 16) (old_mem (old_mem (old_mem hp16))))) (mul_C_mem (v 9 0 24) (old_mem hp24))) (mul_C_mem (v 9 0 32) (old_mem (old_mem hp32)))) (mul_C_mem (v 9 0 56) hp56))⟩

#print axioms exact_gate_history
end
end MF25.ChapterSix.HistoryJets.Tilt32
end
