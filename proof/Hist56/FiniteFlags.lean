module
public import Hist56.Restored
public import Hist56.Pricing
public import Hist56.Planes

@[expose] public section

-- ZeroSlack.lean
section
namespace MF25.ChapterSix.ZeroSlack
open StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
/-- Two transparent witness cutoffs suffice for the exact list, without
sorting all pair rows or redoing the large global classification. -/
def cheap (D : Finset ℕ) (a b z : ℕ) :=
 if a=6 ∧ b=4 ∧ z=10 then min (ForcedHigh.price D a b z) (cutFee D a b z 8)
 else if b=2 ∧ (z=10 ∨ z=14) then min (ForcedHigh.price D a b z) (cutFee D a b z 4)
 else ForcedHigh.price D a b z
def basePrice : GateWord → ℕ
  | []=>0
  | (a,b,z)::l => basePrice l + cheap (gatePivots l) a b z
theorem charge_best (D : Finset ℕ) (a b z : ℕ) : charge D a b z≤best D a b z z := by
  suffices ∀ ls,bounds D a b z ls≤best D a b z z from this _
  intro ls;induction ls with
  | nil => exact le_rfl
  | cons u ls ih => exact (min_le_right ..).trans ((min_le_right ..).trans ih)
theorem best_base (D : Finset ℕ) (a b z : ℕ) :
    ∀ n,best D a b z n≤ForcedHigh.price D a b z
  | 0=>le_rfl
  | n+1=>(min_le_right ..).trans (best_base D a b z n)
theorem best_cut (D : Finset ℕ) (a b z u : ℕ) :
    ∀ n,u<n → best D a b z n≤cutFee D a b z u
  | 0,h=>by omega
  | n+1,h=>by
    rcases Nat.eq_or_lt_of_le (Nat.le_of_lt_succ h) with rfl|hl
    · exact min_le_left ..
    · exact (min_le_right ..).trans (best_cut D a b z u n hl)
theorem charge_cheap (D : Finset ℕ) (a b z : ℕ) : charge D a b z ≤ cheap D a b z := by
  apply (charge_best D a b z).trans
  unfold cheap
  split
  next h=> exact le_min (best_base ..) (best_cut _ _ _ _ _ _ (by omega))
  next => split
          next h=> exact le_min (best_base ..) (best_cut _ _ _ _ _ _ (by omega))
          next => exact best_base ..
theorem le_base : ∀ l, total l≤basePrice l
  | []=>le_rfl
  | (a,b,z)::l=>Nat.add_le_add (le_base l) (charge_cheap (gatePivots l) a b z)
set_option maxRecDepth 16384
set_option maxHeartbeats 4800000
theorem exact32_packed : ∀ l∈listed32,
   basePrice l+((gatePivots l).filter (fun i=>i≤56)).card=57 := by decide +kernel
theorem budget32 {l : GateWord} (hl:l∈listed32) :
    total l+((gatePivots l).filter (fun i=>i≤56)).card≤57 :=
  (Nat.add_le_add_right (le_base l) _).trans_eq (exact32_packed l hl)
#print axioms budget32
end MF25.ChapterSix.ZeroSlack


namespace MF25.ChapterSix.ZeroSlack
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.MainBudget MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
theorem exchange {n : ℕ} {v : Fin n → ℝ} {t : Finset ℝ}
    (hi : AlgebraicIndependent ℚ v) (hr : ∀ i, v i∈scalars t) (hk : t.card≤n)
    {a : ℝ} (ha : a∈scalars t) : IsAlgebraic (Algebra.adjoin ℚ (range v)) a := by
  let M := AlgebraicIndependent.matroid ℚ ℝ
  have hv : M.Indep (range v) := AlgebraicIndependent.matroid_indep_iff.mpr
    ((algebraicIndependent_subtype_range hi.injective).mpr hi)
  have bound : M.eRk (M.closure (t : Set ℝ)) ≤ M.eRk (range v) := by
    rw [M.eRk_closure_eq,hv.eRk_eq_encard,hi.injective.encard_range,
        ENat.card_eq_coe_fintype_card,Fintype.card_fin]
    exact (M.eRk_le_encard _).trans (by rw [Set.encard_coe_eq_coe_finsetCard];exact_mod_cast hk)
  have inCl {a : ℝ} (ha : a ∈ scalars t) : a∈M.closure (t : Set ℝ) := by
    unfold M
    rw [AlgebraicIndependent.matroid_closure_eq]
    exact (Subalgebra.mem_algebraicClosure _ _).mpr (scalar_algebraic ha)
  have sub : range v ⊆ M.closure (t : Set ℝ) := by rintro _ ⟨i,rfl⟩;exact inCl (hr i)
  have same := (M.isRkFinite_of_finite (finite_range v)).closure_eq_closure_of_subset_of_eRk_ge_eRk sub bound
  rw [M.closure_closure] at same
  have this : a∈M.closure (range v) := same.symm ▸ inCl ha
  unfold M at this
  rw [AlgebraicIndependent.matroid_closure_eq] at this
  exact (Subalgebra.mem_algebraicClosure (Algebra.adjoin ℚ (range v)) ℝ).mp this
theorem terminal {l : GateWord} {V : Reg} {p : ℝ[X]} (h : GateHistory l V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val))
    (budget : total l+((gatePivots l).filter (fun i=>i≤56)).card≤57) :
    ∃ e : ℕ→ℝ[X], GateRows V (gatePivots l) e ∧ ∀ j∈gatePivots l, ∀ n,
       IsAlgebraic (Algebra.adjoin ℚ (range (fun i : Fin 57=>p.coeff i.val))) ((e j).coeff n) := by
  obtain ⟨⟨e,s,hg,hr,hk⟩,_⟩ := exact_budget h
  let A := (gatePivots l).filter (fun i=>i≤56)
  let t := recordRows s A p
  have hh : Known t p := by
    refine (hr.mono (incl_record ..)).recover hg hp ?_
    intro i hi
    rcases le_or_gt i 56 with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars t).zero_mem
  exact ⟨e,hg,fun j hj n => exchange hi (fun i=>hh i.val)
    ((record_size s A p).trans ((Nat.add_le_add_right hk _).trans budget))
    ((hr.mono (incl_record s A p)) j hj n)⟩
theorem terminal32 {l : GateWord} (hl:l∈listed32) {V : Reg} {p : ℝ[X]} (h : GateHistory l V) (hp : p∈V)
    (hd : p.natDegree=56) (hi : AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val)) :
    ∃ e : ℕ→ℝ[X], GateRows V (gatePivots l) e ∧ ∀ j∈gatePivots l, ∀ n,
       IsAlgebraic (Algebra.adjoin ℚ (range (fun i : Fin 57=>p.coeff i.val))) ((e j).coeff n) :=
  terminal h hp hd hi (budget32 hl)
#print axioms terminal32
#print axioms exchange
#print axioms terminal
end
end MF25.ChapterSix.ZeroSlack
end

-- ZeroSlackFlags.lean
section
namespace MF25.ChapterSix.ZeroSlack
open Polynomial Set StructureCompetition.PencilSelection MF25.ChapterSix.LowColumns MF25.ChapterSix.ForcedHigh MF25.ChapterSix.RealHistory
open scoped Polynomial
noncomputable section
/-- The original chronological gate trace, retaining its concrete register
spaces as an index. No extra guard beyond those of GateHistory.push. -/
inductive Trail : GateWord → Reg → List (GateWord×Reg) → Prop
  | start : Trail [] initial [([],initial)]
  | push {l : GateWord} {V : Reg} {p q : ℝ[X]} {a b z : ℕ} {L}
      (prev : Trail l V L) (hp : GateInput V p) (hq : GateInput V q)
      (ha : p.natDegree=a) (hb : q.natDegree=b) (hn : p*q∉V)
      (hm : Move (gatePivots l) a b z)
      (pay : Funded (augment V (p*q)) (gatePivots ((a,b,z)::l)) (gateSpent ((a,b,z)::l))) :
      Trail ((a,b,z)::l) (augment V (p*q)) ((((a,b,z)::l),augment V (p*q))::L)
theorem history_iff_trail {l V} : GateHistory l V ↔ ∃ L, Trail l V L := by
  constructor
  · intro hh;induction hh with
    | start => exact ⟨_,.start⟩
    | push _ hp hq ha hb hn hm py ih =>
      obtain ⟨L,t⟩ := ih
      exact ⟨_,t.push hp hq ha hb hn hm py⟩
  · rintro ⟨_,t⟩;induction t with
    | start => exact .start
    | push _ hp hq ha hb hn hm py ih => exact ih.push hp hq ha hb hn hm py
def fields (s : Finset ℝ) (L : List (GateWord×Reg)) : Prop :=
  ∀ a∈L, ∃ f : ℕ→ℝ[X], GateRows a.2 (gatePivots a.1) f ∧ Recorded s (gatePivots a.1) f
private theorem step_keep {l V} {p q : ℝ[X]} {a b z} {e : ℕ→ℝ[X]} {s : Finset ℝ}
    (prev : GateHistory l V) (hp : GateInput V p) (hq : GateInput V q)
    (ha:p.natDegree=a) (hb:q.natDegree=b) (hn:p*q∉V)
    (pay : Funded (augment V (p*q)) (gatePivots ((a,b,z)::l)) (gateSpent ((a,b,z)::l)))
    (hg : GateRows V (gatePivots l) e) (hr:Recorded s (gatePivots l) e) :
    ∃ t : Finset ℝ, s⊆t ∧ t.card≤s.card+cheap (gatePivots l) a b z ∧
      ∃ f : ℕ→ℝ[X], GateRows (augment V (p*q)) (gatePivots ((a,b,z)::l)) f ∧
                      Recorded t (gatePivots ((a,b,z)::l)) f := by
  obtain ⟨e',_,hg',_,_⟩ := pay
  have rm : rowRemainder (gatePivots l) e (p*q) ∈ augment V (p*q) :=
    (augment V (p*q)).sub_mem (new_mem V (p*q)) (old_mem (hg.proj_mem _))
  obtain ⟨hnz,hnd⟩ := hg.enter hn
  have hz := (Finset.mem_insert.mp (hg'.shape _ rm hnz)).resolve_right hnd
  obtain ⟨hw,hd,he,_,hs⟩ := hg.new_column hn
  rw [hz] at hs hd
  let D := gatePivots l
  let w := reducedColumn D e (p*q)
  let ok (n : ℕ) := ∃ t : Finset ℝ, s⊆t ∧ Known t w ∧ t.card≤s.card+n
  have meet {a b : ℕ} (f:ok a) (g:ok b) : ok (min a b) := by
    rw [min_def];split <;> assumption
  have base : ok (ForcedHigh.price D a b z) := by
    apply meet
    · obtain ⟨t,ht,hf,hc⟩ := charged_product hg hr hp hq ha hb hz.le
      exact ⟨t,ht,(hr.mono ht).pay_product hf,by simpa only [D,Nat.add_assoc] using hc⟩
    have hh := hr.pay_rows hg prev.program (show SameRow V a p from ⟨hp.mem,hp.monic,ha⟩)
      (show SameRow V b q from ⟨hq.mem,hq.monic,hb⟩) rfl hw hd he
    exact ⟨_,incl_record ..,hh,record_size ..⟩
  have cut (u : ℕ) (hu:u<z) : ok (cutFee D a b z u) := cut_column hg hr hp hq ha hb hz hu
  have hgood : ok (cheap D a b z) := by
    unfold cheap;split
    next h => exact meet base (cut 8 (by omega))
    next => split
            next h=>exact meet base (cut 4 (by omega))
            next =>exact base
  obtain ⟨t,ht,hh,hc⟩ := hgood
  exact ⟨t,ht,hc,_,hs,(hr.mono ht).with_column hh z⟩

theorem trail_funding {l V L} (h : Trail l V L) :
    ∃ s : Finset ℝ, s.card≤basePrice l ∧ fields s L ∧
        ∃ e,GateRows V (gatePivots l) e ∧ Recorded s (gatePivots l) e := by
  induction h with
  | start =>
    obtain ⟨e,s,hg,hr,hk⟩ := funded_start
    refine ⟨s,hk,?_,e,hg,hr⟩
    intro v hv
    rcases List.mem_singleton.mp hv with rfl
    exact ⟨e,hg,hr⟩
  | @push l V p q a b z L prev hp hq ha hb hn _ py ih =>
    obtain ⟨s,hk,record,e,hg,hr⟩ := ih
    obtain ⟨t,ht,hcard,f,hg',hr'⟩ := step_keep (history_iff_trail.mpr ⟨L,prev⟩) hp hq ha hb hn py hg hr
    refine ⟨t,hcard.trans (Nat.add_le_add_right hk _),?_,f,hg',hr'⟩
    intro v hv
    rcases List.mem_cons.mp hv with rfl|hv
    · exact ⟨f,hg',hr'⟩
    obtain ⟨g,hg₀,hr₀⟩ := record v hv
    exact ⟨g,hg₀,hr₀.mono ht⟩
/-- Every concrete reduced register space of the full flag over an independent
output, not the potentially infinite collection of raw multiplication parameters. -/
theorem flag32 {l V L} (hl:l∈listed32) (h : Trail l V L) {p : ℝ[X]} (hp:p∈V)
    (hd:p.natDegree=56) (hi:AlgebraicIndependent ℚ (fun i:Fin 57=>p.coeff i.val)) :
    ∀ u∈L, ∃ f : ℕ→ℝ[X], GateRows u.2 (gatePivots u.1) f ∧ ∀ j∈gatePivots u.1, ∀ n,
      IsAlgebraic (Algebra.adjoin ℚ (range (fun i : Fin 57=>p.coeff i.val))) ((f j).coeff n) := by
  obtain ⟨s,hk,hfields,e,hg,hr⟩ := trail_funding h
  let A := (gatePivots l).filter (fun i=>i≤56)
  let t := recordRows s A p
  have hh : Known t p := by
    refine (hr.mono (incl_record ..)).recover hg hp ?_
    intro i hi
    rcases le_or_gt i 56 with hu|hu
    · exact record_known _ _ (Finset.mem_filter.mpr ⟨hi,hu⟩)
    rw [coeff_eq_zero_of_natDegree_lt (hd.trans_lt hu)]
    exact (scalars t).zero_mem
  have tight : t.card≤57 := (record_size s A p).trans ((Nat.add_le_add_right hk _).trans_eq (exact32_packed l hl))
  intro u hu
  obtain ⟨f,hf,ff⟩ := hfields u hu
  exact ⟨f,hf,fun j hj n=>exchange hi (fun i=>hh i.val) tight ((ff.mono (incl_record s A p)) j hj n)⟩
#print axioms history_iff_trail
#print axioms flag32
end
end MF25.ChapterSix.ZeroSlack
end

-- MarkedHistory.lean
section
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
end

-- ScalarFiber.lean
section
namespace MF25.ChapterSix.ScalarFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def paste {n : ℕ} (x : Fin n→ℝ) (t : ℝ) : Fin (n+1)→ℝ := Fin.lastCases t x
private def plug {n : ℕ} : ((Fin n→ℝ)×ℝ) →ₗ[ℝ] (Fin (n+1)→ℝ) where
  toFun v := paste v.1 v.2
  map_add' x y := by ext i;refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste]
  map_smul' r y := by ext i;refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste]
theorem generic_scalar {n : ℕ} {S : Set (VectorAt (n+1))} (h:Thin S) :
    ∃ g : VectorAt n→ℝ, IsPoly g ∧ (∀ᵐ x ∂volume, g x ≠0) ∧
      ∀ x, g x≠0 → Set.Finite {t:ℝ|paste x t ∈ S} := by
  obtain ⟨f,hf,ha,hz⟩ := h
  obtain ⟨w,hw⟩ := ha.exists
  let tw := w (Fin.last (n+1))
  let g (x:VectorAt n) := f (paste x tw)
  have hg : IsPoly g := hf.comp ((PMap.linear plug).comp (PMap.id.prod (PMap.const tw)))
  have he : paste (fun i=>w i.castSucc) tw = w := by
    ext i
    refine Fin.lastCases ?_ (fun i=>?_) i <;> simp [paste,tw]
  refine ⟨g,hg,polynomial_ae_ne volume hg (a:=fun i=>w i.castSucc) ?_,?_⟩
  · change f _≠0; rwa [he]
  intro x hx
  have ht : IsPoly (fun t=>f (paste x t)) := hf.comp
    ((PMap.linear plug).comp ((PMap.const x).prod PMap.id))
  obtain ⟨p,hp⟩ := real_polynomial ht
  have hp0 : p≠0 := by
    intro h;apply hx;simpa [g,h] using hp tw
  apply (Polynomial.finite_setOfPred_isRoot hp0).subset
  intro t ht
  exact (hp t).symm.trans (hz _ (subset_closure ht))
#print axioms generic_scalar
end
end MF25.ChapterSix.ScalarFiber
end

-- MarkedIncidence.lean
section
namespace MF25.ChapterSix.Marked
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
theorem semi_row {E : Type} [AddCommGroup E] [Module ℝ E] (D : Finset ℕ) (j n : ℕ)
    {V : E→Reg} (hv : VariableReg V) {y:E→ℝ} (hy:IsPoly y) : Semi (fun x => rowTest D (V x) j n (y x)) := by
  let T := E×Wire j
  let f (x:T) := make x.2
  have hf : Rows f := make_rows.pull PMap.snd
  have hd : Short f := make_short.pull (fun x:T=>x.2)
  have diag : Semi (fun x:T => ∀ k∈D,(f x).coeff k=if j=k then 1 else 0) := by
    apply Semi.all_finset
    intro k _
    exact ((hf k).sub (.const _)).zero.congr fun _=>sub_eq_zero
  have obs : Semi (fun x:T => (f x).coeff n=y x.1) :=
    ((hf n).sub (hy.comp PMap.fst)).zero.congr fun _=>sub_eq_zero
  exact (Semi.const (j∈D)).and ((hv.test PMap.fst hf hd).and (diag.and obs)).exists_vector
theorem semi_observe (w : GateWord) (D : Finset ℕ) {E : Type} [AddCommGroup E] [Module ℝ E]
    (j n : ℕ) {y : E→ℝ} (hy : IsPoly y) {P : E→Prop} (hP : Semi P)
    {V : E → Reg} {p : E → ℝ[X]} (hv : VariableReg V) (hp : Rows p) (hd : Short p) :
    Semi (fun x => observe w D (V x) (p x) j n (y x) (P x)) := by
  induction w generalizing D E with
  | nil => exact (hv.test PMap.id hp hd).and hP
  | cons triple w ih =>
    obtain ⟨a,b,z⟩ := triple
    let T := E × TripleWire a b z
    let f (x : T) := make x.2.1.1
    let g (x : T) := make x.2.1.2
    let h (x : T) := make x.2.2
    have hf : Rows f := make_rows.pull (PMap.fst.comp (PMap.fst.comp PMap.snd))
    have hg : Rows g := make_rows.pull (PMap.snd.comp (PMap.fst.comp PMap.snd))
    have hh : Rows h := make_rows.pull (PMap.snd.comp PMap.snd)
    have hdf : Short f := make_short.pull (fun x : T => x.2.1.1)
    have hdg : Short g := make_short.pull (fun x : T => x.2.1.2)
    have hdh : Short h := make_short.pull (fun x : T => x.2.2)
    have hv' : VariableReg (fun x : T => V x.1) := hv.pull PMap.fst
    have he : VariableReg (fun x : T => augment (V x.1) (f x*g x)) :=
      VariableReg.extend hv' (hf.mul hg) (hdf.mul hdg)
    have obs := semi_row (insert z D) j n he (hy.comp PMap.fst)
    have hn := ih (insert z D) (hy.comp PMap.fst) ((hP.preimage PMap.fst).or obs) he (hp.pull PMap.fst) (hd.pull Prod.fst)
    have eq1 (u : T→ℝ) (hu : IsPoly u) : Semi (fun x => u x = 1) := by
      exact (hu.sub (.const 1)).zero.congr fun _ => sub_eq_zero
    have tests := (eq1 _ (hf a)).and ((eq1 _ (hg b)).and ((eq1 _ (hh z)).and
      ((hf 0).zero.and ((hg 0).zero.and ((hv.test PMap.fst hf hdf).and
      ((hv.test PMap.fst hg hdg).and ((hv.test PMap.fst (hf.mul hg) (hdf.mul hdg)).neg.and
      ((he.test PMap.id hh hdh).and hn))))))))
    exact (Semi.const (0<b)).and ((Semi.const (b≤a)).and ((Semi.const (z∉D)).and tests.exists_vector))

private theorem var_initial {E : Type} [AddCommGroup E] [Module ℝ E] :
    VariableReg (fun _ : E => initial) := by
  have hh : VariableReg (fun _ : E => ℝ ∙ (1:ℝ[X])) := by
    simpa only [augment,bot_sup_eq] using
      (VariableReg.extend (V := fun _ : E => ⊥) (p := fun _ => 1) variable_zero (Rows.fixed 1) (Short.fixed 1))
  exact VariableReg.extend hh (Rows.fixed X) (Short.fixed X)

def initialCoords (x : VectorAt 57) : VectorAt 56 := fun i=> x i.castSucc
theorem pInit : PMap initialCoords := PMap.linear
  (show (VectorAt 57) →ₗ[ℝ] (VectorAt 56) from ⟨⟨initialCoords,fun _ _=>rfl⟩,fun _ _=>rfl⟩)
def combined (l : GateWord) (j n : ℕ) : Set (VectorAt 57) :=
  {x | (make (initialCoords x)).coeff 56≠0 ∧ relation l (make (initialCoords x)) j n (x (Fin.last 57))}
theorem semi_combined (l j n) : Semi (fun x=>x∈combined l j n) := by
  let hp := (make_rows (n:=57)).pull pInit
  have hy := (PMap.proj (Fin.last 57)).scalar
  have r := semi_observe l.reverse {0,1} j n hy
    ((Semi.const False).or (semi_row {0,1} j n var_initial hy)) var_initial hp
    (make_short.pull initialCoords)
  exact (hp 56).zero.neg.and (r.congr fun x=>(relation_iff ..).symm)
theorem combined_thin {l : GateWord} (hl:l∈listed32) (j n) : Thin (combined l j n) := by
  apply thin_of_dependent (semi_combined ..)
  rintro x ⟨hn,V,L,tr,hp,u,hu,hs⟩ hi
  let v := initialCoords x
  have hcomp : AlgebraicIndependent ℚ v := hi.comp _ (Fin.castSucc_injective 57)
  have hd : (make v).natDegree=56 := natDegree_eq_of_le_of_coeff_ne_zero (make_height v) hn
  have he : (fun i : Fin 57 => (make v).coeff i.val)=v := funext (make_get v)
  obtain ⟨f,hg,hf⟩ := flag32 hl tr hp hd (he.symm ▸ hcomp) u hu
  obtain ⟨hj,hy⟩ := (row_iff hg).mp hs
  have a := hf j hj n
  rw [he,hy] at a
  have hnot : Fin.last 57 ∉ Set.range (@Fin.castSucc 57) := by
    rintro ⟨i,h⟩;exact (Fin.castSucc_ne_last i) h
  have ht := hi.transcendental_adjoin hnot
  have ee : x '' Set.range (@Fin.castSucc 57) = Set.range v := by
    ext z;constructor
    · rintro ⟨_,⟨i,rfl⟩,rfl⟩;exact ⟨i,rfl⟩
    · rintro ⟨i,rfl⟩;exact ⟨i.castSucc,⟨i,rfl⟩,rfl⟩
  rw [ee] at ht
  exact ht a
#print axioms combined_thin
end
end MF25.ChapterSix.Marked
end

-- GeneralFlags56.lean
section
namespace MF25.ChapterSix.FlagFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack MF25.ChapterSix.Marked MF25.ChapterSix.ScalarFiber
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def Good (P : VectorAt 56→Prop) := ∃ g : VectorAt 56→ℝ, IsPoly g ∧
    (∀ᵐ x ∂volume,g x≠0) ∧ ∀ x,g x≠0→P x
theorem Good.mono {P Q} (h : Good P) (m : ∀x,P x→Q x) : Good Q := by
  obtain ⟨g,hg,ha,hp⟩:=h
  exact ⟨g,hg,ha,fun x hn=>m x (hp x hn)⟩
theorem Good.all {ι : Type} [Fintype ι] {P : ι→VectorAt 56→Prop} (h : ∀i, Good (P i)) :
    Good (fun x=>∀i,P i x) := by
  classical
  choose g hg ha hp using h
  have res (s : Finset ι) : Good (fun x=>∀i∈s,P i x) := by
    induction s using Finset.induction with
    | empty => exact ⟨fun _=>1,.const 1,ae_of_all _ (fun _=>one_ne_zero),by simp⟩
    | @insert i s hi ih =>
      obtain ⟨f,hf,af,hh⟩:=ih
      exact ⟨fun x=>g i x*f x,(hg i).mul hf,((ha i).and af).mono (fun _ k=>mul_ne_zero k.1 k.2),
        by
          intro x hx j hj
          rcases (mul_ne_zero_iff.mp hx) with ⟨he,hs⟩
          rcases Finset.mem_insert.mp hj with rfl|hj
          · exact hp _ x he
          exact hh x hs j hj⟩
  exact (res Finset.univ).mono fun x k i=>k i (Finset.mem_univ i)
def options (l : GateWord) (x : VectorAt 56) (j n:ℕ) : Set ℝ :=
  {t | (make x).coeff 56≠0 ∧ relation l (make x) j n t}
theorem finite_options {l} (hl : l∈listed32) (j n) :
    Good (fun x=>(options l x j n).Finite) := by
  obtain ⟨g,hg,ha,hh⟩ := generic_scalar (combined_thin hl j n)
  refine ⟨g,hg,ha,fun x hx => (hh x hx).subset ?_⟩
  intro t ht
  have he : initialCoords (paste x t)=x := by funext i;simp [initialCoords,paste]
  simpa only [combined,options,Set.mem_ofPred_eq,he,paste,Fin.lastCases_last] using ht
def occurs (l : GateWord) (x : VectorAt 56) (w : GateWord) (V : Reg) : Prop :=
  ∃ U L, (make x).coeff 56≠0 ∧ Trail l U L ∧ make x∈U ∧ (w,V)∈L
private theorem span_columns {V D e} (r : GateRows V D e) :
    V = Submodule.span ℝ (Set.range (fun i : D => e i.val)) := by
  apply le_antisymm
  · intro p hp;rw [←r.reconstruct hp]
    exact Submodule.sum_mem _ (fun i hi=>mul_C_mem _ (Submodule.subset_span ⟨⟨i,hi⟩,rfl⟩))
  · apply Submodule.span_le.mpr
    rintro _ ⟨i,rfl⟩
    exact r.stored i i.property
theorem stage_finite {l} (hl:l∈listed32) (w : GateWord) :
    Good (fun x=>Set.Finite {V|occurs l x w V}) := by
  classical
  let D := gatePivots w
  have gg : Good (fun x=>∀ j:D,∀ n:Fin (j.val+1),(options l x j n).Finite) :=
    Good.all (fun i=>Good.all (fun n=>finite_options hl i.val n.val))
  apply gg.mono
  intro x ho
  let A := (j:D)→(n:Fin (j.val+1))→(options l x j n)
  have (j:D) (n:Fin (j.val+1)) : Finite (options l x j n) := (ho j n).to_subtype
  let build (a:A) := Submodule.span ℝ (Set.range (fun j:D=>make (fun n=> (a j n).val)))
  apply (Set.finite_range build).subset
  rintro V ⟨U,L,ht,tr,hp,hm⟩
  obtain ⟨_,_,hh,_⟩ := trail_funding tr
  obtain ⟨e,r,_⟩ := hh (w,V) hm
  have opt (j:D) (n:Fin (j.val+1)) : (e j).coeff n∈options l x j n :=
    ⟨ht,U,L,tr,hp,(w,V),hm,(row_iff r).mpr ⟨j.property,rfl⟩⟩
  let a : A := fun j n=>⟨_,opt j n⟩
  refine ⟨a,?_⟩
  have hr : GateRows V D e := r
  have he : (fun j:D=>make (fun n:Fin (j.val+1)=>(a j n).val))=(fun j:D=>e j.val) := by
    funext j
    exact make_inv (Nat.lt_succ_of_le (hr.bound j j.property))
  exact (congrArg (fun b:D→ℝ[X]=>Submodule.span ℝ (Set.range b)) he).trans (span_columns hr).symm
#print axioms stage_finite
end
end MF25.ChapterSix.FlagFiber

namespace MF25.ChapterSix.FlagFiber
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module MF25.ChapterSix.RealHistory MF25.ChapterSix.ZeroSlack
open scoped Polynomial
noncomputable section
set_option maxRecDepth 8192
def chronology : GateWord→List GateWord
  | [] => [[]]
  | g::l => (g::l)::chronology l
theorem trail_labels {l V L} (h:Trail l V L) : L.map Prod.fst=chronology l := by
  induction h with
  | start=>rfl
  | push _ _ _ _ _ _ _ _ ih=> simp only [List.map_cons,chronology,ih]
private theorem finite_lists {α : Type} (S:Set α) (hs:S.Finite) (m:ℕ) :
    Set.Finite {L:List α|L.length=m ∧ ∀a∈L,a∈S} := by
  induction m with
  | zero =>
    apply (Set.finite_singleton ([]:List α)).subset
    intro L ⟨h,_⟩;exact Set.mem_singleton_iff.mpr (List.length_eq_zero_iff.mp h)
  | succ m ih=>
    apply ((hs.prod ih).image (fun p:α×List α=>p.1::p.2)).subset
    rintro L ⟨hn,hm⟩
    cases L with
    | nil=>simp at hn
    | cons a l=>
      exact ⟨(a,l),⟨hm _ List.mem_cons_self,by simpa using hn,fun b hb=>hm _ (List.mem_cons_of_mem a hb)⟩,rfl⟩
def flags (l:GateWord) (x:VectorAt 56) : Set (List (GateWord×Reg)) :=
  {L| ∃ V, (make x).coeff 56≠0 ∧ Trail l V L ∧ make x∈V}
theorem flag_finite {l:GateWord} (hl:l∈listed32) : Good (fun x=>(flags l x).Finite) := by
  classical
  let D := (chronology l).toFinset
  have g : Good (fun x=>∀w:D,Set.Finite {V|occurs l x w V}) :=
    Good.all (fun w=>stage_finite hl w)
  apply g.mono
  intro x h
  let pool (w:D) : Set (GateWord×Reg) := (fun V:Reg=>(w.val,V)) '' {V|occurs l x w V}
  have hfin : (⋃w:D,pool w).Finite := Set.finite_iUnion (fun w=>(h w).image _)
  apply (finite_lists _ hfin (chronology l).length).subset
  rintro L ⟨V,he,tr,hp⟩
  have hk := trail_labels tr
  refine ⟨by simpa only [List.length_map] using congrArg List.length hk,?_⟩
  rintro ⟨w,W⟩ hm
  have hw : w∈D := by
    apply List.mem_toFinset.mpr;rw [←hk];exact List.mem_map.mpr ⟨(w,W),hm,rfl⟩
  exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,W,⟨V,L,he,tr,hp,hm⟩,rfl⟩
/-- One proper algebraic exception suffices for all 32 histories. Each element of
the fiber is the entire sequence of register subspaces, not a raw parameter tuple. -/
theorem thirty_two_finite :
    ∃ g : VectorAt 56→ℝ, IsPoly g ∧ (∀ᵐ x ∂volume,g x≠0) ∧
        ∀ x,g x≠0→∀l∈listed32,(flags l x).Finite := by
  have all := Good.all (fun l:listed32=>flag_finite l.property)
  exact all.mono fun x h l hl=>h ⟨l,hl⟩
#print axioms thirty_two_finite
end
end MF25.ChapterSix.FlagFiber
end
