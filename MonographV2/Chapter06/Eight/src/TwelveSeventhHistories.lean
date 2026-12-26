import SeventhRootGap
/-! EIGHT-FLAGS §2: recover weighted membership of actual products from a
chronological history. At a repeated square compare to a saved genuine
old product, even if unrelated higher pivots were created in between. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096

def weight8 (n : ℕ) := (n+7)/8
theorem wmono {a b : ℕ} (h : a≤b) : weight8 a≤weight8 b :=
  Nat.div_le_div_right (by omega : a+7≤b+7)

def Control (F V : Reg) := ∀ p∈V, p∈F^(weight8 p.natDegree)

theorem raised {F : Reg} {i j : ℕ} (h1 : (1:ℝ[X])∈F) (h : i≤j) : F^i≤F^j :=
  pow_le_pow_right (Submodule.one_le.mpr h1) h

theorem product_level {F : Reg} {i j k : ℕ} {p q : ℝ[X]} (h1 : (1:ℝ[X])∈F)
    (hp : p∈F^i) (hq : q∈F^j) (h : i+j≤k) : p*q∈F^k := by
  apply raised h1 h
  rw [pow_add]
  exact Submodule.mul_mem_mul hp hq

private theorem start_cut {V} (hh : GateHistory e8s V) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧
       Control (levels t H) V := by
  cases hh with
  | @push _ E f g _ _ _ prev hf hg df dg _ _ _ =>
    obtain ⟨e,_,rows,_,_⟩ := prev.funded
    let t := quarticSlope e
    have he : E≤alignedRows 1 t := by
      intro p hp
      exact rows.align4 (by decide) (by decide) hp
        (prev.cap (by decide : ∀ j∈gatePivots e4s,j≤4) p hp)
    let H := f*g
    have hm : H.Monic := hf.monic.mul hg.monic
    have hd : H.natDegree=8 := by rw [show H=f*g from rfl,hf.monic.natDegree_mul hg.monic,df,dg]
    have k2 : H∈alignedRows 2 t := aligned_mul (i:=1) (j:=1) (by decide) (by decide) (he hf.mem) (he hg.mem)
    have hV : augment E H≤levels t H := augment_le (he.trans le_sup_left) (new_mem _ _)
    have h1 : (1:ℝ[X])∈levels t H := old_mem (low_aligned (by simp))
    refine ⟨t,H,hm,hd,k2,?_⟩
    intro p hp
    by_cases hz : p.natDegree=0
    · change p∈(levels t H)^(weight8 p.natDegree)
      rw [hz,show weight8 0=0 by decide,pow_zero,Submodule.one_eq_span,
        eq_C_of_natDegree_eq_zero hz]
      exact Submodule.mem_span_singleton.mpr ⟨p.coeff 0,by simp [smul_eq_C_mul]⟩
    apply raised h1 (show 1≤weight8 p.natDegree by unfold weight8;omega)
    rw [pow_one];exact hV hp

theorem high_preserve {F V W : Reg} {D : Finset ℕ} {e u : ℕ→ℝ[X]} {z : ℕ}
    {q : ℝ[X]} (hg : GateRows V D e) (nw : GateRows W (insert z D) u)
    (hW : W=augment V q) (hdeg : q.natDegree=z) (hq : q∈F^(weight8 z))
    (hF : (1:ℝ[X])∈F) (hV : Control F V) : Control F W := by
  intro p hp
  have hle : V≤W := hW ▸ le_sup_left
  by_cases h : p.natDegree<z
  · exact hV _ ((pivot_slice_stable hg nw hle h).mp hp)
  obtain ⟨P,hP,a,e'⟩ := mem_augment.mp (hW ▸ hp)
  have hl : P.natDegree≤p.natDegree := by
    have ee : P=p-a • q := by rw [←e',add_sub_cancel_right]
    conv_lhs => rw [ee,smul_eq_C_mul]
    exact (natDegree_sub_le ..).trans (max_le le_rfl ((natDegree_C_mul_le a q).trans (hdeg.trans_le (Nat.le_of_not_gt h)))) 
  have hh := (F^(weight8 p.natDegree)).add_mem
    (raised hF (wmono hl) (hV _ hP)) ((F^(weight8 p.natDegree)).smul_mem a (raised hF (wmono (by omega)) hq))
  exact e' ▸ hh

theorem old_pair (a : ℕ) {l V} (h : GateHistory l V) (hi : (a,a,2*a) ∈ l) :
    ∃ p q : ℝ[X], SameRow V a p ∧ SameRow V a q ∧ p*q∈V := by
  induction h with
  | start => simp at hi
  | @push l W p q b c z prev hp hq dp dq hn m _ ih =>
    rcases List.mem_cons.mp hi with E|hin
    · have e := Prod.mk.inj E
      rcases e with ⟨rfl,e⟩
      rcases Prod.mk.inj e with ⟨rfl,_⟩
      exact ⟨p,q,⟨old_mem hp.mem,hp.monic,dp⟩,⟨old_mem hq.mem,hq.monic,dq⟩,new_mem _ _⟩
    obtain ⟨f,g,hf,hg,hm⟩ := ih hin
    exact ⟨f,g,⟨old_mem hf.mem,hf.normal,hf.degree⟩,⟨old_mem hg.mem,hg.normal,hg.degree⟩,old_mem hm⟩
def stepTest (l : GateWord) (a b z : ℕ) : Prop :=
  (z=a+b ∧ weight8 a+weight8 b≤weight8 z) ∨
  (b=a ∧ (a,a,2*a)∈l ∧ weight8 a+weight8 (previous (gatePivots l) a)≤weight8 z ∧
    weight8 (a+previous (gatePivots l) a)≤weight8 z)
instance (l : GateWord) (a b z : ℕ) : Decidable (stepTest l a b z) := by unfold stepTest; infer_instance

theorem step_control {F : Reg} (hF : (1:ℝ[X])∈F)
    {l V a b z} {f g : ℝ[X]} (prev : GateHistory l V)
    (hf : GateInput V f) (hg : GateInput V g) (df : f.natDegree=a) (dg : g.natDegree=b)
    (hn : f*g∉V) (hnew : Funded (augment V (f*g)) (insert z (gatePivots l))
      (gateSpent ((a,b,z)::l))) (hz : z∉gatePivots l) (ctrl : Control F V)
    (test : stepTest l a b z) : Control F (augment V (f*g)) := by
  obtain ⟨e,_,rows,_,_⟩ := prev.funded
  obtain ⟨u,_,nw,_,_⟩ := hnew
  have hf' : f∈F^(weight8 a) := df ▸ ctrl _ hf.mem
  have hg' : g∈F^(weight8 b) := dg ▸ ctrl _ hg.mem
  rcases test with ⟨rfl,room⟩|⟨hab,inold,room,cap⟩
  · apply high_preserve rows nw rfl _ (product_level hF hf' hg' room) hF ctrl
    rw [hf.monic.natDegree_mul hg.monic,df,dg]
  rw [hab] at dg hg'
  obtain ⟨f₀,g₀,ff,gg,hm⟩ := old_pair a prev inold
  let m := previous (gatePivots l) a
  have sf : SameRow V a f := ⟨hf.mem,hf.monic,df⟩
  have sg : SameRow V a g := ⟨hg.mem,hg.monic,dg⟩
  have d₁ : (f-f₀).natDegree≤m := sf.difference ff rows
  have d₂ : (g-g₀).natDegree≤m := sg.difference gg rows
  have k₁ := raised hF (wmono d₁) (ctrl _ (V.sub_mem hf.mem ff.mem))
  have k₂ := raised hF (wmono d₂) (ctrl _ (V.sub_mem hg.mem gg.mem))
  let v := f*g-f₀*g₀
  have eq : v=g*(f-f₀)+f₀*(g-g₀) := by dsimp [v];ring
  have hfd : f₀∈F^(weight8 a) := ff.degree ▸ ctrl _ ff.mem
  have vm : v∈F^(weight8 z) := eq ▸ (F^(weight8 z)).add_mem
    (product_level hF hg' k₁ room) (product_level hF hfd k₂ room)
  have vd : v.natDegree≤a+m := by
    rw [eq];exact (natDegree_add_le ..).trans (max_le
      (natDegree_mul_le.trans (Nat.add_le_add dg.le d₁)) (natDegree_mul_le.trans (Nat.add_le_add ff.degree.le d₂)))
  have no : v∉V := fun h => hn ((sub_add_cancel (f*g) (f₀*g₀)) ▸ V.add_mem h hm)
  have ew : augment V (f*g) = augment V v :=
    augment_eq (show f*g-v∈V by dsimp [v];rw [sub_sub_cancel];exact hm)
  have rp : rowProjection (gatePivots l) e v ∈ F^(weight8 z) := by
    apply (F^(weight8 z)).sum_mem
    intro i hi
    by_cases he : v.coeff i=0
    · simp [he]
    have di := ((le_natDegree_of_ne_zero he).trans vd)
    have eg := ctrl _ (rows.stored i hi)
    rw [rows.degree hi] at eg
    exact mul_C_mem _ (raised hF ((wmono di).trans cap) eg)
  obtain ⟨_,de,_,same,rw'⟩ := rows.new_column no
  have hkeep : reducedColumn (gatePivots l) e v ∈ F^(weight8 z) :=
    mul_C_mem _ ((F^(weight8 z)).sub_mem vm rp)
  have cz := nw.column (Finset.mem_insert_self z _)
  have ins := rw'.shape (u z) (ew ▸ cz.mem) cz.normal.ne_zero
  rw [cz.degree] at ins
  have id := (Finset.mem_insert.mp ins).resolve_right hz
  exact high_preserve rows nw (ew.trans same) (de.trans id.symm) hkeep hF ctrl

/-- Newest-first suffix with a literal local proof that every step is affordable. -/
def allowed : GateWord→GateWord→Prop
  | [],_ => True
  | (a,b,z)::s,l => allowed s l ∧ stepTest (s++l) a b z
instance (s l : GateWord) : Decidable (allowed s l) := by
  induction s with
  | nil => exact isTrue trivial
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    change Decidable (allowed s l ∧ stepTest (s++l) a b z)
    let _ := ih
    infer_instance

theorem allowed_suffix {s : GateWord} {V : Reg} (h : GateHistory (s++e8s) V)
    (ok : allowed s e8s) :
    ∃ (t : ℝ) (H : ℝ[X]), H.Monic ∧ H.natDegree=8 ∧ H∈alignedRows 2 t ∧ Control (levels t H) V := by
  induction s generalizing V with
  | nil => exact start_cut h
  | cons v s ih =>
    obtain ⟨a,b,z⟩ := v
    cases h with
    | push hh hf hg df dg hn hm pay =>
      obtain ⟨t,H,mono,dd,hh',hc⟩ := ih hh ok.1
      exact ⟨t,H,mono,dd,hh',step_control (old_mem (low_aligned (by simp))) hh hf hg df dg hn pay hm.2.2.2.2.1 hc ok.2⟩
def twelveSeventhTails : Finset GateWord := {
  [(32,32,56),(32,32,64),(24,8,32),(16,8,24),(8,8,16)] /- #2 -/,
  [(32,32,56),(32,32,64),(16,16,32),(16,8,24),(8,8,16)] /- #3 -/,
  [(32,32,56),(32,32,64),(16,16,24),(16,16,32),(8,8,16)] /- #4 -/,
  [(32,32,56),(32,32,64),(16,8,24),(16,16,32),(8,8,16)] /- #5 -/,
  [(32,32,56),(16,16,24),(32,32,64),(16,16,32),(8,8,16)] /- #6 -/,
  [(32,24,56),(32,16,48),(16,16,24),(16,16,32),(8,8,16)] /- #7 -/,
  [(32,24,56),(24,24,48),(16,16,24),(16,16,32),(8,8,16)] /- #8 -/,
  [(32,24,56),(16,16,23),(16,16,24),(16,16,32),(8,8,16)] /- #10 -/,
  [(32,24,56),(16,16,22),(16,16,24),(16,16,32),(8,8,16)] /- #11 -/,
  [(32,24,56),(16,16,21),(16,16,24),(16,16,32),(8,8,16)] /- #12 -/,
  [(32,24,56),(16,16,20),(16,16,24),(16,16,32),(8,8,16)] /- #13 -/,
  [(40,16,56),(24,24,40),(24,24,48),(16,8,24),(8,8,16)] /- #21 -/}
def twelveSeventhWords : Finset GateWord := twelveSeventhTails.image (· ++ e8s)
theorem twelve_words_card : twelveSeventhWords.card=12 := by decide +kernel
private theorem twelve_inputs_ok : ∀ w∈twelveSeventhTails, allowed w e8s := by decide +kernel
theorem twelve_seventh_dependent {l V} (hl : l∈twelveSeventhWords) (h : GateHistory l V)
    {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i:Fin 57 => p.coeff i.val) := by
  obtain ⟨s,hs,rfl⟩ := Finset.mem_image.mp hl
  obtain ⟨t,H,hm,hH,ha,hc⟩ := allowed_suffix h (twelve_inputs_ok _ hs)
  have hp' := hc p hp
  rw [hd,show weight8 56=7 by decide] at hp'
  exact seventh_level_dependent hm hH ha hp' hd

theorem twelve_seventh_closure_thin : Thin (wordUnion56 twelveSeventhWords) :=
  finite_history_family_thin twelveSeventhWords fun _ hl _ hh _ hp hd => twelve_seventh_dependent hl hh hp hd

def twentyTwoWords := tenPlaneWords ∪ twelveSeventhWords
theorem twenty_two_distinct : twentyTwoWords.card=22 := by decide +kernel
theorem twenty_two_closure_thin : Thin (wordUnion56 twentyTwoWords) := by
  have he : wordUnion56 twentyTwoWords=wordUnion56 tenPlaneWords∪wordUnion56 twelveSeventhWords := by
    ext x
    simp only [twentyTwoWords,wordUnion56,Set.mem_ofPred_eq,Finset.mem_union,Set.mem_union]
    grind
  obtain ⟨f,hf,af,e⟩ := ten_plane_closure_thin
  obtain ⟨g,hg,ag,k⟩ := twelve_seventh_closure_thin
  refine ⟨fun x => f x*g x,hf.mul hg,(af.and ag).mono (fun _ h => mul_ne_zero h.1 h.2),?_⟩
  rw [he,closure_union]
  rintro x (h|h)
  · exact mul_eq_zero.mpr (Or.inl (e _ h))
  exact mul_eq_zero.mpr (Or.inr (k _ h))

theorem twenty_two_measure_zero : MeasureTheory.volume (closure (wordUnion56 twentyTwoWords))=0 :=
  twenty_two_closure_thin.null

#print axioms allowed_suffix
#print axioms twelve_words_card
#print axioms twelve_seventh_closure_thin
#print axioms twenty_two_distinct
#print axioms twenty_two_closure_thin
#print axioms twenty_two_measure_zero
end
end MF25.ChapterSix.RealHistory
