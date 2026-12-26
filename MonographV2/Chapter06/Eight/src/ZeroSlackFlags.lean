import ZeroSlack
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
