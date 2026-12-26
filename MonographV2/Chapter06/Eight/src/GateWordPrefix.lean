import WordSemialgebraic
import EightGatePrograms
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
