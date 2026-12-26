import ZeroSlackFlags
import WordSemialgebraic
namespace MF25.ChapterSix.Marked
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def rowTest (D : Finset ℕ) (V : Reg) (j n : ℕ) (y : ℝ) : Prop :=
  j∈D ∧ ∃ v : Wire j, make v∈V ∧ (∀ k∈D,(make v).coeff k=if j=k then 1 else 0) ∧ (make v).coeff n=y
theorem row_iff {D V j n y e} (h : GateRows V D e) :
    rowTest D V j n y ↔ j∈D ∧ (e j).coeff n=y := by
  constructor
  · rintro ⟨hj,v,hv,eq,hz⟩
    have he : make v = e j := by
      rw [←h.reconstruct hv,←h.reconstruct (h.stored j hj)]
      unfold rowProjection
      apply Finset.sum_congr rfl
      intro k hk
      rw [eq k hk,h.diagonal j hj k hk]
    exact ⟨hj,he ▸ hz⟩
  · rintro ⟨hj,hz⟩
    refine ⟨hj,coordinates (j+1) (e j),?_⟩
    rw [make_inv (Nat.lt_succ_of_le (h.bound _ hj))]
    exact ⟨h.stored _ hj,h.diagonal j hj,hz⟩
def seen (L : List (GateWord×Reg)) (j n : ℕ) (y : ℝ) :=
  ∃ u∈L, rowTest (gatePivots u.1) u.2 j n y
theorem seen_cons (l V L j n y) :
  seen ((l,V)::L) j n y ↔ rowTest (gatePivots l) V j n y ∨ seen L j n y := by
  constructor
  · rintro ⟨u,hu,h⟩
    obtain rfl|hL := List.mem_cons.mp hu
    · exact Or.inl h
    exact Or.inr ⟨u,hL,h⟩
  · rintro (h|⟨u,hu,h⟩)
    · exact ⟨(l,V),List.mem_cons_self,h⟩
    exact ⟨u,List.mem_cons_of_mem _ hu,h⟩
theorem seen_singleton (l V j n y) :
    seen [(l,V)] j n y ↔ rowTest (gatePivots l) V j n y := by
  constructor
  · rintro ⟨u,h,k⟩
    obtain rfl := List.mem_singleton.mp h
    exact k
  · intro h;exact ⟨_,List.mem_singleton_self _,h⟩
def observe : GateWord → Finset ℕ → Reg → ℝ[X] → ℕ → ℕ → ℝ → Prop → Prop
  | [],_,V,p,_,_,_,P => p∈V ∧ P
  | (a,b,z)::u,D,V,p,j,n,y,P => 0 < b ∧ b ≤ a ∧ z ∉ D ∧ ∃ w : TripleWire a b z,
      (make w.1.1).coeff a=1 ∧ (make w.1.2).coeff b=1 ∧ (make w.2).coeff z=1 ∧
      (make w.1.1).coeff 0=0 ∧ (make w.1.2).coeff 0=0 ∧
      make w.1.1∈V ∧ make w.1.2∈V ∧ make w.1.1*make w.1.2∉V ∧
      make w.2∈augment V (make w.1.1*make w.1.2) ∧
      observe u (insert z D) (augment V (make w.1.1*make w.1.2)) p j n y
        (P ∨ rowTest (insert z D) (augment V (make w.1.1*make w.1.2)) j n y)
private theorem deg_monic (d : ℕ) {v : Wire d} (h : (make v).coeff d=1) :
    (make v).natDegree=d ∧ (make v).Monic := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height v) (h.trans_ne one_ne_zero)
  exact ⟨hd,show (make v).leadingCoeff=1 by rwa [← coeff_natDegree, hd]⟩
private theorem push_of_rows {l V L f g a b z w} (tr : Trail l V L)
    (hf : GateInput V f) (hg : GateInput V g) (ha : f.natDegree=a) (hb : g.natDegree=b)
    (ho:b≤a) (hn:f*g∉V) (hz:z∉gatePivots l) (hw:w∈augment V (f*g))
    (hd:w.natDegree=z) (hm:w.Monic) :
    Trail ((a,b,z)::l) (augment V (f*g)) ((((a,b,z)::l),augment V (f*g))::L) := by
  have hh := history_iff_trail.mpr ⟨L,tr⟩
  obtain ⟨k,m,py⟩ := hh.funded.step hh.program hf hg (by omega) hn
  rw [ha,hb] at m py
  obtain ⟨e,s,rows,hr,hk⟩ := py
  have mem := rows.shape w hw hm.ne_zero
  rw [hd] at mem
  obtain rfl := (Finset.mem_insert.mp mem).resolve_right hz
  exact tr.push hf hg ha hb hn m ⟨e,s,rows,hr,hk⟩
theorem observe_sound (w : GateWord) {l V L p j n y P} (tr : Trail l V L)
    (past : P → seen L j n y) (obs : observe w (gatePivots l) V p j n y P) :
    ∃ W T, Trail (w.reverse++l) W T ∧ p∈W ∧ seen T j n y := by
  induction w generalizing l V L P with
  | nil => exact ⟨_,_,tr,obs.1,past obs.2⟩
  | cons v w ih =>
    obtain ⟨a,b,z⟩ := v
    obtain ⟨hpos,hle,hz,q,eq1,eq2,eq3,h0,h1,hf,hg,hn,hw,hnxt⟩ := obs
    obtain ⟨df,mf⟩ := deg_monic a eq1
    obtain ⟨dg,mg⟩ := deg_monic b eq2
    obtain ⟨dw,mw⟩ := deg_monic z eq3
    have ntr := push_of_rows tr ⟨hf,mf,by omega,h0⟩ ⟨hg,mg,by omega,h1⟩ df dg hle hn hz hw dw mw
    simp only [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih ntr _ hnxt
    rintro (h|h)
    · exact (seen_cons ..).mpr (Or.inr (past h))
    exact (seen_cons ..).mpr (Or.inl h)
theorem observe_complete {l V L} (tr : Trail l V L) {w p j n y P}
    (tail : observe w (gatePivots l) V p j n y (P ∨ seen L j n y)) :
    observe (l.reverse++w) {0,1} initial p j n y (P ∨ rowTest {0,1} initial j n y) := by
  induction tr generalizing w with
  | start =>
    simpa only [List.reverse_nil,List.nil_append, seen_singleton,gatePivots] using tail
  | @push l V f g a b z L prev hf hg ha hb hn hm py ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    obtain ⟨e,s,rows,_,_⟩ := py
    have hz : z∈gatePivots ((a,b,z)::l) := Finset.mem_insert_self z _
    let rr := rows.column hz
    let q : TripleWire a b z := ((coordinates (a+1) f,coordinates (b+1) g),coordinates (z+1) (e z))
    refine ⟨hm.2.2.1,hm.2.2.2.1,hm.2.2.2.2.1,q,?_⟩
    simp only [q,make_inv (by omega : f.natDegree<a+1),
      make_inv (by omega : g.natDegree<b+1),make_inv (Nat.lt_succ_of_le rr.degree.le)]
    refine ⟨ha ▸ hf.monic.coeff_natDegree,hb ▸ hg.monic.coeff_natDegree,rr.top,
      hf.vanishes,hg.vanishes,hf.mem,hg.mem,hn,rr.mem,?_⟩
    simpa only [seen_cons,gatePivots,or_assoc,or_left_comm,or_comm] using tail
def relation (l : GateWord) (p : ℝ[X]) (j n : ℕ) (y : ℝ) :=
  ∃ V L, Trail l V L ∧ p∈V ∧ seen L j n y
theorem relation_iff (l p j n y) : relation l p j n y ↔
    observe l.reverse {0,1} initial p j n y (False ∨ rowTest {0,1} initial j n y) := by
  constructor
  · rintro ⟨V,L,tr,hp,hs⟩
    have h := observe_complete (w:=[]) (P:=False) tr (show
      observe [] _ V p j n y (False∨seen L j n y) from ⟨hp,Or.inr hs⟩)
    simpa only [List.append_nil] using h
  · intro h
    simpa only [relation,List.reverse_reverse,List.append_nil] using observe_sound l.reverse Trail.start
      (P:=False∨rowTest {0,1} initial j n y) (by
        rintro (h|h);exact False.elim h;exact ⟨([],initial),List.mem_singleton_self _,h⟩) h
#print axioms relation_iff
end
end MF25.ChapterSix.Marked
