import UpperPlaneHistories
/-! For EIGHT-FLAGS rows #19/#20 the repeated 16+16 product has new
pivot 24. Its missing row 28 recovers one input coefficient at pivot 12
over the previous space. This is the literal BELLMAN §1(2) forced-row rule. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
private def U32 : Finset ℕ := {0,1,2,4,8,12,16,32}
private def D24 : Finset ℕ := insert 24 U32
private def pre32 (b : ℕ) : GateWord := (16,16,32)::upperPlane b
private def pre24 (b : ℕ) : GateWord := (16,16,24)::pre32 b
private theorem piv32 (b : ℕ) : gatePivots (pre32 b) = U32 := by
  change gatePivots (pre32 0) = U32; decide
private theorem piv24 (b : ℕ) : gatePivots (pre24 b) = D24 := congrArg (insert 24) (piv32 b)
private theorem fund32 {V b} (h : GateHistory (pre32 b) V) : Funded V U32 24 := by
  have H := continue_funding [(16,16,32)] (upperPlane b) (k:=14) (fun _ h=>upper_plane_funding h) h
  change Funded V (gatePivots (pre32 b)) (14+suffixCharge [(16,16,32)] (upperPlane b)) at H
  rw [piv32] at H
  exact (show 14+suffixCharge [(16,16,32)] (upperPlane b)=24 from by change 14+suffixCharge [(16,16,32)] (upperPlane 0)=24; decide) ▸ H

private def missing12 : Finset ℕ := {1,2,4,8}
private theorem pair_known {V W e u s} {f g : ℝ[X]} (old : GateRows V U32 e)
    (rec : Recorded s U32 e) (nw : GateRows W D24 u) (hVW : V≤W) (hm : f*g∈W)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=16) (dg : g.natDegree=16) :
    ∃ t : Finset ℝ, s ⊆ t ∧ Known t (f*g) ∧ t.card≤s.card+9 := by
  let t₁ := recordRows s (lowInputs U32 16) f
  let t := recordRows t₁ missing12 g
  have ht₁ : s ⊆ t₁ := incl_record ..
  have ht₂ : t₁ ⊆ t := incl_record ..
  have ht := ht₁.trans ht₂
  have rec' := rec.mono ht
  have fk : Known t f := (rec.operand old hf).mono (by rw [df];exact ht₂)
  have g12 := old.column (by decide : 12∈U32)
  have h32 := old.column (by decide : 32∈U32)
  have H : SameRow W 32 (f*g) :=
    ⟨hm,hf.monic.mul hg.monic,by rw [hf.monic.natDegree_mul hg.monic,df,dg]⟩
  have T : SameRow W 32 (e 32) := ⟨hVW h32.mem,h32.normal,h32.degree⟩
  have he := H.difference T nw
  have dprev : previous D24 32=24 := by decide
  rw [dprev] at he
  have force : (f*g).coeff 28 = (e 32).coeff 28 := by
    exact sub_eq_zero.mp (show (f*g-e 32).coeff 28=0 from coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide)))
  let v := g-C (g.coeff 12)* e 12
  have hv : v∈V := V.sub_mem hg.mem (mul_C_mem _ g12.mem)
  have vk : Known t v := by
    apply rec'.recover old hv
    intro j hj
    change (g-C (g.coeff 12)* e 12).coeff j ∈ scalars t
    rw [coeff_sub,coeff_C_mul,old.diagonal 12 (by decide : 12∈U32) j hj]
    by_cases he : 12=j
    · subst j; simp
    rw [ite_eq_right he,mul_zero,sub_zero]
    by_cases h0 : j=0
    · subst j;rw [hg.vanishes];exact (scalars _).zero_mem
    by_cases h16 : j=16
    · subst j;rw [←dg,hg.monic.coeff_natDegree];exact (scalars _).one_mem
    by_cases hhigh : 16<j
    · rw [coeff_eq_zero_of_natDegree_lt (dg.trans_lt hhigh)];exact (scalars _).zero_mem
    exact record_known _ _ (show j∈missing12 by
      simp only [U32,Finset.mem_insert,Finset.mem_singleton] at hj
      simp only [missing12,Finset.mem_insert,Finset.mem_singleton];omega)
  have ft : (f*e 12).coeff 28=1 := by
    have m := hf.monic.mul g12.normal
    have d : (f*e 12).natDegree=28 := by rw [hf.monic.natDegree_mul g12.normal,df,g12.degree]
    exact d ▸ m.coeff_natDegree
  have id : f*g = f*v+C (g.coeff 12)*(f*e 12) := by dsimp [v];ring
  rw [id,coeff_add,coeff_C_mul,ft,mul_one] at force
  have yn : g.coeff 12 ∈ scalars t := by
    rw [show g.coeff 12 = (e 32).coeff 28-(f*v).coeff 28 by linarith only [force]]
    exact (scalars _).sub_mem (rec' 32 (by decide) 28) ((fk.mul vk) 28)
  have gm : g = v+C (g.coeff 12)* e 12 := (sub_add_cancel ..).symm
  have gk : Known t g := gm ▸ vk.add ((rec' 12 (by decide)).scale yn)
  have c₁ : (lowInputs U32 16).card=5 := by decide
  have c₂ : missing12.card=4 := by decide
  have ht1 : t₁.card ≤s.card+5 := c₁ ▸ record_size s (lowInputs U32 16) f
  have ht2 : t.card ≤t₁.card+4 := c₂ ▸ record_size t₁ missing12 g
  exact ⟨t,ht,fk.mul gk,by omega⟩
theorem repeat24_funded {W b} (h : GateHistory (pre24 b) W) : Funded W D24 33 := by
  cases h with
  | @push _ V f g _ _ _ hh hf hg df dg hn _ pay =>
    obtain ⟨e,s,old,rec,hc⟩ := fund32 hh
    obtain ⟨u,_,nw,_,_⟩ := pay
    rw [show gatePivots ((16,16,24)::pre32 b)=D24 from piv24 b] at nw
    obtain ⟨t,ht,fk,ts⟩ := pair_known old rec nw le_sup_left (new_mem V (f*g)) hf hg df dg
    let k := (rowRemainder U32 e (f*g)).natDegree
    obtain ⟨_,_,_,_,new'⟩ := old.new_column hn
    have h24 := nw.column (by decide : 24∈D24)
    have hnew := new'.shape (u 24) h24.mem h24.normal.ne_zero
    rw [h24.degree] at hnew
    have eq : 24=k := (Finset.mem_insert.mp hnew).resolve_right (by decide)
    have H : Funded (augment V (f*g)) (insert k U32) 33 :=
      ⟨_,t,new',(rec.mono ht).with_column ((rec.mono ht).pay_product fk) _,by omega⟩
    rw [←eq] at H
    exact H

private theorem last_two {b V} (h : GateHistory (tail19++upperPlane b) V) {p : ℝ[X]}
    (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have hpre (W : Reg) (hh : GateHistory (pre24 b) W) : Funded W (gatePivots (pre24 b)) 33 :=
    (piv24 b).symm ▸ repeat24_funded hh
  have H := continue_funding [(32,24,56)] (pre24 b) hpre h
  have hB := (actual_end_test H hp hd (by decide) hi).2
  have B : 33+suffixCharge [(32,24,56)] (pre24 b) +
       ((gatePivots ([(32,24,56)]++pre24 b)).filter (fun i=>i≤56)).card=56 := by
    change 33+suffixCharge [(32,24,56)] (pre24 0) +
       ((gatePivots ([(32,24,56)]++pre24 0)).filter (fun i=>i≤56)).card=56
    decide +kernel
  omega

def lowerFour : Finset GateWord := {tail33++e6s 4 4,tail33++e6s 4 2,
                                    tail50++e6s 4 4,tail50++e6s 4 2}
def tenPlaneWords : Finset GateWord := lowerFour ∪ upperResolved ∪ {tail19++upperPlane 8,tail19++upperPlane 4}

theorem ten_plane_words_card : tenPlaneWords.card=10 := by decide +kernel

theorem ten_plane_closure_thin : Thin (wordUnion56 tenPlaneWords) := by
  apply finite_history_family_thin
  intro l hl V hh p hp hd
  simp only [tenPlaneWords,Finset.mem_union,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with ((h|h)|h|h)
  · apply four_plane_histories_no_independent_output (l:=l) _ hh hp hd
    simp only [lowerFour,Finset.mem_insert,Finset.mem_singleton] at h
    rcases h with rfl|rfl|rfl|rfl <;> constructor
  · exact upper_four_no_independent h hh hp hd
  · subst l;exact last_two hh hp hd
  · subst l;exact last_two hh hp hd

theorem ten_plane_closure_null : MeasureTheory.volume (closure (wordUnion56 tenPlaneWords))=0 :=
  ten_plane_closure_thin.null

theorem ten_plane_closure_empty : interior (closure (wordUnion56 tenPlaneWords))=∅ :=
  ten_plane_closure_thin.empty

#print axioms repeat24_funded
#print axioms ten_plane_words_card
#print axioms ten_plane_closure_thin
#print axioms ten_plane_closure_null
#print axioms ten_plane_closure_empty
end
end MF25.ChapterSix.RealHistory
