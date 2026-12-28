module
public import Hist56.Pricing
public import StructureCompetition.IsolatedGaps.Exception

@[expose] public section

-- FourPlaneHistories.lean
section
/-! EIGHT-FLAGS §3: for an actual (8,6) two-pivot extension after the quartic,
count the whole reduced plane, not its two consecutive product certificates. -/
namespace MF25.ChapterSix.RealHistory
open Polynomial StructureCompetition.PencilSelection Submodule Module
open scoped Polynomial
noncomputable section
def e4s : GateWord := [(2,2,4),(1,1,2)]
def e8s : GateWord := (4,4,8)::e4s
def e6s (a b : ℕ) : GateWord := (a,b,6)::e8s
private def d46 : Finset ℕ := {0,1,2,4,6,8}
private theorem piv46 (a b : ℕ) : gatePivots (e6s a b) = d46 := by change gatePivots (e6s 0 0) = d46; decide
private theorem witnesses8 {V : Reg} {l : GateWord} (h : GateHistory ((4,4,8)::l) V) :
    ∃ f g : ℝ[X], f∈V ∧ g∈V ∧ f.Monic ∧ g.Monic ∧ f.natDegree=4 ∧ g.natDegree=4 ∧ f*g∈V := by
  cases h with
  | push _ hf hg hd₁ hd₂ _ _ _ =>
    exact ⟨_,_,old_mem hf.mem,old_mem hg.mem,hf.monic,hg.monic,hd₁,hd₂,new_mem _ _⟩

private theorem witnesses46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V) :
    ∃ f g : ℝ[X], f∈V ∧ g∈V ∧ f.Monic ∧ g.Monic ∧ f.natDegree=4 ∧ g.natDegree=4 ∧ f*g∈V := by
  cases h with
  | push prev _ _ _ _ _ _ _ =>
    obtain ⟨f,g,hf,hg,hf',hg',hdf,hdg,hm⟩ := witnesses8 prev
    exact ⟨f,g,old_mem hf,old_mem hg,hf',hg',hdf,hdg,old_mem hm⟩

private theorem slope46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V)
    {e : ℕ→ℝ[X]} (hg : GateRows V d46 e) :
    (e 8).coeff 7 = 2 * (e 4).coeff 3 := by
  obtain ⟨f,g,hf,hh,hm,hg',hd,hd',hfg⟩ := witnesses46 h
  have hi : 4∈d46 := by decide
  have hk : previous d46 4=2 := by decide
  have hs := aligned_mul (i:=1) (j:=1) (by decide) (by decide)
    (hg.align4 hi hk hf hd.le) (hg.align4 hi hk hh hd'.le)
  have fq : SameRow V 8 (f*g) := ⟨hfg,hm.mul hg',by rw [hm.natDegree_mul hg',hd,hd']⟩
  have he := (hg.column (by decide : 8∈d46)).difference fq hg
  rw [show previous d46 8=6 by decide] at he
  have hx := coeff_eq_zero_of_natDegree_lt (he.trans_lt (by decide : 6<7))
  rw [coeff_sub,sub_eq_zero] at hx
  have hz := (aligned_iff.mp hs).2
  change (f*g).coeff 7 = ((2:ℕ):ℝ) * (e 4).coeff 3 * (f*g).coeff 8 at hz
  rw [fq.top,mul_one] at hz
  exact hx.trans hz

private def marks (e : ℕ→ℝ[X]) : Finset ℝ :=
  {(e 4).coeff 3,(e 6).coeff 3,(e 6).coeff 5,(e 8).coeff 3,(e 8).coeff 5}

private theorem marks_size (e : ℕ→ℝ[X]) : (marks e).card≤5 := by
  unfold marks
  calc _ ≤ _ := Finset.card_insert_le ..
       _ ≤ _ := Nat.add_le_add_right (Finset.card_insert_le ..) 1
       _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1
       _ ≤ _ := Nat.add_le_add_right (Nat.add_le_add_right (Nat.add_le_add_right (Finset.card_insert_le ..) 1) 1) 1
       _ = _ := by simp

private theorem save46 {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V)
    {e : ℕ→ℝ[X]} (hg : GateRows V d46 e) : Recorded (marks e) d46 e := by
  intro i hi j
  by_cases hj : j∈d46
  · rw [hg.diagonal i hi j hj]
    split <;> simp
  by_cases hb : i<j
  · rw [coeff_eq_zero_of_natDegree_lt ((hg.bound i hi).trans_lt hb)]
    exact (scalars _).zero_mem
  have h8 : i≤8 := by
    simp only [d46,Finset.mem_insert,Finset.mem_singleton] at hi
    omega
  have h7 : (e 8).coeff 7 ∈ scalars (marks e) := by
    rw [slope46 h hg]
    exact (scalars _).mul_mem (by norm_num) (scalar_recorded (by simp [marks]))
  have H : i=4 ∧ j=3 ∨ i=6 ∧ (j=3 ∨ j=5) ∨ i=8 ∧ (j=3 ∨ j=5 ∨ j=7) := by
    simp only [d46,Finset.mem_insert,Finset.mem_singleton] at hi hj
    omega
  rcases H with ⟨rfl,rfl⟩|⟨rfl,rfl|rfl⟩|⟨rfl,rfl|rfl|rfl⟩ <;>
    first | exact h7 | exact scalar_recorded (by simp [marks])

theorem saved_plane_funding {V : Reg} {a b : ℕ} (h : GateHistory (e6s a b) V) :
    Funded V (gatePivots (e6s a b)) 5 := by
  obtain ⟨e,_,hg,_,_⟩ := h.funded
  rw [piv46] at hg ⊢
  exact ⟨e,marks e,hg,save46 h hg,marks_size e⟩

private theorem actual_new_pivot_unique {D : Finset ℕ} {V : Reg} {k k' z z' : ℕ}
    (h : Funded V (insert z D) k) (h' : Funded V (insert z' D) k')
    (hn : z' ∉ D) : z'=z := by
  obtain ⟨e,_,g,_,_⟩ := h
  obtain ⟨e',_,g',_,_⟩ := h'
  have c := g'.column (Finset.mem_insert_self z' D)
  have hi := g.shape _ c.mem c.normal.ne_zero
  rw [c.degree] at hi
  exact (Finset.mem_insert.mp hi).resolve_right hn

def suffixCharge : GateWord → GateWord → ℕ
  | [],_ => 0
  | (a,b,z)::s,l => suffixCharge s l + gatePrice (gatePivots (s++l)) a b z

/-- Propagate a stronger funding receipt through an *actual* fixed continuation.
The pivot returned by the fresh step is the original pivot by uniqueness. -/
theorem continue_funding (s l : GateWord) {k : ℕ}
    (hprefix : ∀ V, GateHistory l V → Funded V (gatePivots l) k) {V : Reg}
    (h : GateHistory (s++l) V) :
    Funded V (gatePivots (s++l)) (k+suffixCharge s l) := by
  induction s generalizing V with
  | nil => exact hprefix V h
  | cons x s ih =>
    obtain ⟨a,b,z⟩ := x
    cases h with
    | push prev hf hg ha hb hn step paid =>
      have h₀ := ih prev
      obtain ⟨z',hm,hf'⟩ := h₀.step prev.program hf hg (by rw [ha,hb]; exact step.2.2.2.1) hn
      rw [ha,hb] at hm hf'
      have hu := actual_new_pivot_unique paid hf' hm.2.2.2.2.1
      subst z'
      simpa only [List.cons_append,suffixCharge,gatePivots,Nat.add_assoc] using hf'

def tail33 : GateWord := [(32,24,56),(16,16,24),(16,16,32),(8,8,16)]
def tail50 : GateWord := [(28,28,56),(14,14,22),(14,14,28),(8,6,14)]
inductive LostQuarticPlane : GateWord → Prop where
  | row33 : LostQuarticPlane (tail33 ++ e6s 4 4)
  | row34 : LostQuarticPlane (tail33 ++ e6s 4 2)
  | row50 : LostQuarticPlane (tail50 ++ e6s 4 4)
  | row51 : LostQuarticPlane (tail50 ++ e6s 4 2)

/-- For all four literal eight-gate histories from EIGHT-FLAGS §3 the 57 output
coordinates cannot be algebraically independent. This is not a no-solution claim. -/
theorem four_plane_histories_no_independent_output {V : Reg} {l : GateWord}
    (hl : LostQuarticPlane l) (hg : GateHistory l V) {p : ℝ[X]} (hp : p∈V)
    (hd : p.natDegree=56) : ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have bad (s : GateWord) (b : ℕ) (h : GateHistory (s++e6s 4 b) V)
      (loss : 5+suffixCharge s (e6s 4 b) + ((gatePivots (s++e6s 4 b)).filter (fun i=>i≤56)).card < 57) : False := by
    have hg' := continue_funding s (e6s 4 b) (k:=5) (fun _ h=>saved_plane_funding h) h
    exact (not_le.mpr loss) (actual_end_test hg' hp hd (by decide) hi).2
  cases hl with
  | row33 => exact bad _ _ hg (by decide +kernel)
  | row34 => exact bad _ _ hg (by decide +kernel)
  | row50 => exact bad _ _ hg (by decide +kernel)
  | row51 => exact bad _ _ hg (by decide +kernel)

#print axioms saved_plane_funding
#print axioms continue_funding
#print axioms four_plane_histories_no_independent_output
end
end MF25.ChapterSix.RealHistory
end

-- FourPlaneMeasure.lean
section
/-! The four actual source rows EIGHT-FLAGS #33/#34/#50/#51 have a null
degree-56 coefficient image and empty interior. No closure claim is made. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps MeasureTheory
noncomputable section
def fourPlaneImage : Set (VectorAt 56) :=
  {x | ∃ l, LostQuarticPlane l ∧ ∃ V, GateHistory l V ∧ ∃ p : ℝ[X],
      p ∈ V ∧ p.natDegree = 56 ∧ x = fun i : Fin 57 => p.coeff i.val}

theorem four_plane_image_dependent (x : VectorAt 56) (hx : x ∈ fourPlaneImage) :
    ¬ AlgebraicIndependent ℚ x := by
  obtain ⟨l,hl,V,hv,p,hp,hd,rfl⟩ := hx
  exact four_plane_histories_no_independent_output hl hv hp hd

theorem four_plane_image_null : volume fourPlaneImage = 0 := by
  apply measure_mono_null _ (ae_iff.mp (independent_vectors 56))
  intro x hx
  exact four_plane_image_dependent x hx

theorem four_plane_image_empty_interior : interior fourPlaneImage = ∅ := by
  apply Set.eq_empty_of_forall_notMem
  intro x hx
  obtain ⟨y,hy,hm⟩ := ((mem_closure_iff_frequently.mp
    (Measure.dense_of_ae (independent_vectors 56) x)).and_eventually
      (isOpen_interior.mem_nhds hx)).exists
  exact four_plane_image_dependent _ (interior_subset hm) hy

#print axioms four_plane_image_dependent
#print axioms four_plane_image_null
#print axioms four_plane_image_empty_interior
end
end MF25.ChapterSix.RealHistory
end

-- WordSemialgebraic.lean
section
/-! Semialgebraic representation of the fixed words of the real normalized gate
recorder. The fresh degree label is tested by a monic witness in the new space.
No definability of the auxiliary field of funded coefficients is assumed. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection MeasureTheory Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
abbrev Wire (n : ℕ) := Fin (n+1) → ℝ
abbrev TripleWire (a b z : ℕ) := (Wire a × Wire b) × Wire z
private theorem wire_deg (n : ℕ) {v : Wire n} (h : (make v).coeff n = 1) :
    (make v).natDegree = n ∧ (make v).Monic := by
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height v) (h.trans_ne one_ne_zero)
  exact ⟨hd,show (make v).leadingCoeff=1 by rwa [← coeff_natDegree, hd]⟩

def walk : GateWord → Finset ℕ → Reg → ℝ[X] → Prop
  | [],_,V,p => p∈V
  | (a,b,z)::u,D,V,p => 0 < b ∧ b ≤ a ∧ z ∉ D ∧ ∃ y : TripleWire a b z,
      (make y.1.1).coeff a=1 ∧ (make y.1.2).coeff b=1 ∧ (make y.2).coeff z=1 ∧
      (make y.1.1).coeff 0=0 ∧ (make y.1.2).coeff 0=0 ∧
      make y.1.1∈V ∧ make y.1.2∈V ∧ make y.1.1*make y.1.2∉V ∧
      make y.2∈augment V (make y.1.1*make y.1.2) ∧
      walk u (insert z D) (augment V (make y.1.1*make y.1.2)) p

private theorem realize_pivot {l : GateWord} {V : Reg} {f g w : ℝ[X]} {a b z : ℕ}
    (hh : GateHistory l V) (hf : GateInput V f) (hg : GateInput V g)
    (ha : f.natDegree=a) (hb : g.natDegree=b) (hle : b≤a) (hn : f*g∉V)
    (hz : z∉gatePivots l) (hw : w∈augment V (f*g)) (hd : w.natDegree=z) (hm : w.Monic) :
    GateHistory ((a,b,z)::l) (augment V (f*g)) := by
  obtain ⟨k,move,pay⟩ := hh.funded.step hh.program hf hg (by omega) hn
  rw [ha,hb] at move pay
  obtain ⟨e,s,rows,hrec,hsize⟩ := pay
  have hp := rows.shape w hw hm.ne_zero
  rw [hd] at hp
  obtain rfl := (Finset.mem_insert.mp hp).resolve_right hz
  exact .push hh hf hg ha hb hn move ⟨e,s,rows,hrec,hsize⟩

theorem walk_sound (w : GateWord) {l V p} (hh : GateHistory l V) (hw : walk w (gatePivots l) V p) :
    ∃ W, GateHistory (w.reverse++l) W ∧ p∈W := by
  induction w generalizing l V with
  | nil => exact ⟨_,hh,hw⟩
  | cons v w ih =>
    obtain ⟨a,b,z⟩ := v
    obtain ⟨hpos,hle,hz,y,hfa,hgb,hwz,hf0,hg0,hf,hg,hn,hnew,hnext⟩ := hw
    obtain ⟨ef,mf⟩ := wire_deg a hfa
    obtain ⟨eg,mg⟩ := wire_deg b hgb
    obtain ⟨ew,mw⟩ := wire_deg z hwz
    have H := realize_pivot hh ⟨hf,mf,by omega,hf0⟩ ⟨hg,mg,by omega,hg0⟩
      ef eg hle hn hz hnew ew mw
    simpa only [List.reverse_cons,List.append_assoc,List.singleton_append] using ih H hnext

theorem walk_complete {l V} (hh : GateHistory l V) {w p} (hh' : walk w (gatePivots l) V p) :
    walk (l.reverse++w) {0,1} initial p := by
  induction hh generalizing w with
  | start => exact hh'
  | @push l V f g a b z prev hf hg ha hb hn move pay ih =>
    rw [List.reverse_cons,List.append_assoc,List.singleton_append]
    apply ih
    obtain ⟨e,s,rows,hrec,hsize⟩ := pay
    have hz : z ∈ gatePivots ((a,b,z)::l) := Finset.mem_insert_self z _
    have rr := rows.column hz
    let y : TripleWire a b z := ((coordinates (a+1) f,coordinates (b+1) g),coordinates (z+1) (e z))
    refine ⟨move.2.2.1,move.2.2.2.1,move.2.2.2.2.1,y,?_⟩
    simp only [y,make_inv (by omega : f.natDegree<a+1),
      make_inv (by omega : g.natDegree<b+1),make_inv (Nat.lt_succ_of_le rr.degree.le)]
    exact ⟨ha ▸ hf.monic.coeff_natDegree,hb ▸ hg.monic.coeff_natDegree,rr.top,
      hf.vanishes,hg.vanishes,hf.mem,hg.mem,hn,rr.mem,hh'⟩

theorem recorded_iff_walk (l : GateWord) (p : ℝ[X]) :
    (∃ V, GateHistory l V ∧ p ∈ V) ↔ walk l.reverse {0,1} initial p := by
  constructor
  · rintro ⟨V,h,hp⟩
    simpa only [List.append_nil] using walk_complete h (w:=[]) hp
  · intro h
    simpa only [List.reverse_reverse,List.append_nil] using walk_sound l.reverse GateHistory.start h
theorem semi_walk (w : GateWord) (D : Finset ℕ) {E : Type} [AddCommGroup E] [Module ℝ E]
    {V : E → Reg} {p : E → ℝ[X]} (hv : VariableReg V) (hp : Rows p) (hd : Short p) :
    Semi (fun x => walk w D (V x) (p x)) := by
  induction w generalizing D E with
  | nil => exact hv.test PMap.id hp hd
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
    have hn := ih (insert z D) he (hp.pull PMap.fst) (hd.pull Prod.fst)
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

theorem history_semialgebraic (l : GateWord) {E : Type} [AddCommGroup E] [Module ℝ E]
    {p : E → ℝ[X]} (hp : Rows p) (hd : Short p) :
    Semi (fun x => ∃ V, GateHistory l V ∧ p x∈V) :=
  (semi_walk l.reverse {0,1} var_initial hp hd).congr fun x => (recorded_iff_walk l (p x)).symm

def word56 (l : GateWord) (x : VectorAt 56) : Prop :=
  (make x).coeff 56 ≠ 0 ∧ ∃ V, GateHistory l V ∧ make x ∈ V

private theorem semi_word56 (l : GateWord) : Semi (word56 l) :=
  (make_rows 56).zero.neg.and (history_semialgebraic l make_rows make_short)

private theorem image_as_words (x : VectorAt 56) :
    x ∈ fourPlaneImage ↔ word56 (tail33++e6s 4 4) x ∨ word56 (tail33++e6s 4 2) x ∨
      word56 (tail50++e6s 4 4) x ∨ word56 (tail50++e6s 4 2) x := by
  constructor
  · rintro ⟨l,hl,V,hh,p,hp,hd,rfl⟩
    have me : make (fun i : Fin 57 => p.coeff i.val) = p :=
      make_inv (by omega : p.natDegree < 57)
    have pn : p ≠ 0 := by intro h;rw [h,natDegree_zero] at hd;omega
    have hc : p.coeff 56 ≠ 0 := by rw [←hd,coeff_natDegree]; exact leadingCoeff_ne_zero.mpr pn
    have hw : word56 l (fun i : Fin 57 => p.coeff i.val) := by
      unfold word56; rw [me]; exact ⟨hc,V,hh,hp⟩
    cases hl with
    | row33 => exact Or.inl hw
    | row34 => exact Or.inr (Or.inl hw)
    | row50 => exact Or.inr (Or.inr (Or.inl hw))
    | row51 => exact Or.inr (Or.inr (Or.inr hw))
  · have H (l : GateWord) (hl : LostQuarticPlane l) (hw : word56 l x) : x ∈ fourPlaneImage := by
      obtain ⟨hc,V,hh,hp⟩ := hw
      refine ⟨l,hl,V,hh,make x,hp,natDegree_eq_of_le_of_coeff_ne_zero (make_height x) hc,?_⟩
      exact funext fun i => (make_get x i).symm
    rintro (h|h|h|h)
    · exact H _ .row33 h
    · exact H _ .row34 h
    · exact H _ .row50 h
    · exact H _ .row51 h

theorem four_plane_image_semialgebraic : Semi (fun x => x ∈ fourPlaneImage) :=
  ((semi_word56 _).or ((semi_word56 _).or ((semi_word56 _).or (semi_word56 _)))).congr
    fun x => (image_as_words x).symm

/-- Stronger than nullity of the raw image: its Euclidean closure is contained
in a single real polynomial zero set which has zero Lebesgue measure. -/
theorem four_plane_closure_thin : Thin fourPlaneImage :=
  thin_of_dependent four_plane_image_semialgebraic four_plane_image_dependent

theorem four_plane_closure_null : volume (closure fourPlaneImage) = 0 := four_plane_closure_thin.null

theorem four_plane_closure_empty_interior : interior (closure fourPlaneImage) = ∅ :=
  four_plane_closure_thin.empty

#print axioms recorded_iff_walk
#print axioms history_semialgebraic
#print axioms four_plane_image_semialgebraic
#print axioms four_plane_closure_thin
#print axioms four_plane_closure_null
#print axioms four_plane_closure_empty_interior
end
end MF25.ChapterSix.RealHistory
end

-- UpperPlaneHistories.lean
section
/-! EIGHT-FLAGS, the other two-plane loss: after the octic, degrees 16 and 12
span a plane in the old square. Its twelve-dimensional ambient has only five
free rows per added pivot, counted jointly. -/
namespace MF25.ChapterSix.RealHistory
open Set Polynomial StructureCompetition StructureCompetition.PencilSelection StructureCompetition.IsolatedGaps StructureCompetition.RealProjection Submodule Module
open scoped Polynomial
noncomputable section
set_option maxRecDepth 4096
private def D0 : Finset ℕ := {0,1,2,4,8}
private def T16 : Finset ℕ := insert 16 (insert 12 (insert 10 (insert 9 (insert 8 (Finset.range 7)))))
private def P16 (e : ℕ → ℝ[X]) : Reg :=
  augment (augment (augment (augment (augment (belowRow 6) (e 8)) (e 8*e 1))
    (e 8*e 2)) (e 8*e 4)) (e 8*e 8)
private def HasRows (s : Finset ℝ) (V : Reg) (D : Finset ℕ) :=
  ∃ e, GateRows V D e ∧ Recorded s D e
private theorem addAbove {s V D p z} (h : HasRows s V D) (hp : Known s p)
    (hm : p.Monic) (hd : p.natDegree=z) (hz : ∀ i∈D, i<z) (hz0 : 0<z) :
    HasRows s (augment V p) (insert z D) := by
  obtain ⟨e,hg,hr⟩ := h
  have hn : p∉V := fun hv => by have hd' := hg.shape p hv hm.ne_zero; rw [hd] at hd'; exact (Nat.lt_irrefl z) (hz _ hd')
  have hh : (rowProjection D e p).natDegree < z :=
    lt_of_le_of_lt (b := z-1)
      (natDegree_sum_le_of_forall_le _ _ (fun i hi => (natDegree_C_mul_le ..).trans ((hg.bound i hi).trans (by have := hz i hi; omega)))) (by omega)
  have he : (rowRemainder D e p).natDegree=z := by
    rw [rowRemainder,natDegree_sub_eq_left_of_natDegree_lt (hh.trans_eq hd.symm),hd]
  obtain ⟨_,_,_,_,hg'⟩ := hg.new_column hn
  exact he ▸ ⟨_,hg',hr.with_column (hr.pay_product hp) _⟩

private theorem baseRows6 (s : Finset ℝ) : HasRows s (belowRow 6) (Finset.range 7) := by
  refine ⟨fun i => X^i,⟨?_,?_,?_,?_⟩,fun i _ => known_X_pow _ i⟩
  · intro p hp _;exact Finset.mem_range.mpr (Nat.lt_succ_of_le (below_iff.mp hp))
  · intro i hi;apply below_iff.mpr; rw [natDegree_X_pow];exact Nat.le_of_lt_succ (Finset.mem_range.mp hi)
  · exact fun i _ => (natDegree_X_pow ..).le
  · intro i _ j _;simp only [coeff_X_pow,eq_comm]

private theorem ambient_rows {s V e} (hg : GateRows V D0 e) (hr : Recorded s D0 e) :
    HasRows s (P16 e) T16 := by
  have mk (i : ℕ) (hi : i∈D0) := hg.column hi
  have d1 := mk 1 (by decide)
  have d2 := mk 2 (by decide)
  have d4 := mk 4 (by decide)
  have d8 := mk 8 (by decide)
  have kn (i : ℕ) (hi : i∈D0) := hr i hi
  have k8 := kn 8 (by decide)
  have h8 := addAbove (baseRows6 s) k8 d8.normal d8.degree (by decide) (by decide)
  have deg (i : ℕ) (hi : i∈D0) : (e 8*e i).natDegree=8+i := by
    rw [d8.normal.natDegree_mul (mk i hi).normal,d8.degree,(mk i hi).degree]
  have h9 := addAbove h8 (k8.mul (kn 1 (by decide))) (d8.normal.mul d1.normal) (deg 1 (by decide)) (by decide) (by decide)
  have h10 := addAbove h9 (k8.mul (kn 2 (by decide))) (d8.normal.mul d2.normal) (deg 2 (by decide)) (by decide) (by decide)
  have h12 := addAbove h10 (k8.mul (kn 4 (by decide))) (d8.normal.mul d4.normal) (deg 4 (by decide)) (by decide) (by decide)
  exact addAbove h12 (k8.mul k8) (d8.normal.mul d8.normal) (deg 8 (by decide)) (by decide) (by decide)
private theorem low_in (e : ℕ → ℝ[X]) {v : ℝ[X]} (hd : v.natDegree≤6) : v∈P16 e :=
  old_mem (old_mem (old_mem (old_mem (old_mem (below_iff.mpr hd)))))

private theorem col8_in (e : ℕ → ℝ[X]) : e 8∈P16 e :=
  old_mem (old_mem (old_mem (old_mem (new_mem _ _))))

private theorem sourceQuartics {V} (h : GateHistory e8s V) :
    ∃ f g : ℝ[X], SameRow V 4 f ∧ SameRow V 4 g ∧ SameRow V 8 (f*g) := by
  cases h with
  | push _ hf hg ha hb _ _ _ =>
    exact ⟨_,_,⟨old_mem hf.mem,hf.monic,ha⟩,⟨old_mem hg.mem,hg.monic,hb⟩,
      ⟨new_mem _ _,hf.monic.mul hg.monic,by rw [hf.monic.natDegree_mul hg.monic,ha,hb]⟩⟩

private theorem square4_in {V e} (hh : GateHistory e8s V) (hg : GateRows V D0 e) :
    e 4 * e 4 ∈ P16 e := by
  obtain ⟨f,g,hf,hg',hfg⟩ := sourceQuartics hh
  have h4 := hg.column (by decide : 4∈D0)
  have h8 := hg.column (by decide : 8∈D0)
  have df : (e 4-f).natDegree ≤ 2 := (h4.difference hf hg).trans_eq (by decide)
  have dg : (e 4-g).natDegree ≤ 2 := (h4.difference hg' hg).trans_eq (by decide)
  have dfg : (f*g-e 8).natDegree ≤ 4 := (hfg.difference h8 hg).trans_eq (by decide)
  have a : ((e 4-f)*e 4).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add df h4.degree.le)
  have b : (f*(e 4-g)).natDegree ≤ 6 := natDegree_mul_le.trans (Nat.add_le_add hf.degree.le dg)
  have hc : ((e 4-f)*e 4+f*(e 4-g)+(f*g-e 8))+e 8 ∈ P16 e :=
    (P16 e).add_mem (low_in _ ((natDegree_add_le ..).trans
      (max_le ((natDegree_add_le ..).trans (max_le a b)) (dfg.trans (by decide))))) (col8_in _)
  convert hc using 1; ring

private theorem ambient_products {V e} (hh : GateHistory e8s V) (hg : GateRows V D0 e)
    {p q : ℝ[X]} (hp : p∈V) (hq : q∈V) : p*q∈P16 e := by
  have zero_col : e 0 = 1 := by
    rw [eq_C_of_natDegree_eq_zero (hg.degree (by decide : 0∈D0)),hg.top (by decide : 0∈D0),map_one]
  have pair (i j : ℕ) (hi : i∈D0) (hj : j∈D0) : e i*e j ∈ P16 e := by
    wlog hij : i≤j generalizing i j
    · rw [mul_comm]; exact this j i hj hi (by omega)
    by_cases h : i+j≤6
    · exact low_in _ (natDegree_mul_le.trans ((Nat.add_le_add (hg.bound i hi) (hg.bound j hj)).trans h))
    have hl : (i=4 ∧ j=4) ∨ (j=8 ∧ (i=0 ∨ i=1 ∨ i=2 ∨ i=4 ∨ i=8)) := by
      simp only [D0,Finset.mem_insert,Finset.mem_singleton] at hi hj; omega
    rcases hl with ⟨rfl,rfl⟩|⟨rfl,hs⟩
    · exact square4_in hh hg
    rw [mul_comm]
    rcases hs with rfl|rfl|rfl|rfl|rfl
    · simpa only [zero_col,mul_one] using col8_in e
    · exact old_mem (old_mem (old_mem (new_mem _ _)))
    · exact old_mem (old_mem (new_mem _ _))
    · exact old_mem (new_mem _ _)
    · exact new_mem _ _
  rw [←hg.reconstruct hp,←hg.reconstruct hq]
  unfold rowProjection
  rw [Finset.sum_mul]
  refine (P16 e).sum_mem fun i hi => ?_
  rw [Finset.mul_sum]
  refine (P16 e).sum_mem fun j hj => ?_
  have hmul := mul_C_mem (V := P16 e) (p.coeff i * q.coeff j) (pair i j hi hj)
  rw [map_mul] at hmul
  convert hmul using 1; ring
private def d16 : Finset ℕ := insert 16 D0
private def d12 : Finset ℕ := insert 12 d16
def upperPlane (b : ℕ) : GateWord := (8,b,12)::(8,8,16)::e8s
private theorem pr0 : gatePivots e8s=D0 := by decide
private theorem pr16 : gatePivots ((8,8,16)::e8s)=d16 := by exact congrArg (insert 16) pr0
private theorem pr12 (b : ℕ) : gatePivots (upperPlane b)=d12 := by exact congrArg (insert 12) pr16
private def extraRows : Finset ℕ := {3,5,6,9,10}

private theorem upper_witness {W b} (h : GateHistory (upperPlane b) W) :
    ∃ (V : Reg) (e : ℕ→ℝ[X]) (s : Finset ℝ),
      GateRows V D0 e ∧ Recorded s D0 e ∧ s.card≤4 ∧ W≤P16 e ∧
        ∀ p∈W, p.natDegree≤8 → p∈V := by
  cases h with
  | @push _ U f₂ g₂ _ _ _ hU hf₂ hg₂ hdf₂ hdg₂ _ m₂ fund₂ =>
    cases hU with
    | @push _ V f₁ g₁ _ _ _ hV hf₁ hg₁ _ _ _ _ fund₁ =>
      obtain ⟨e,s,rows0,rec0,size0⟩ := hV.funded
      rw [pr0] at rows0 rec0
      have hc : gateSpent e8s=4 := by decide
      rw [hc] at size0
      obtain ⟨u,_,ru,_,_⟩ := fund₁
      obtain ⟨v,_,rv,_,_⟩ := fund₂
      let U := augment V (f₁*g₁)
      rw [pr16] at ru
      change GateRows U d16 u at ru
      rw [show gatePivots ((8,b,12)::(8,8,16)::e8s)=d12 from pr12 b] at rv
      change GateRows (augment U (f₂*g₂)) d12 v at rv
      have fromU (p : ℝ[X]) (hp : p∈U) (hd : p.natDegree<16) : p∈V :=
        (pivot_slice_stable rows0 ru le_sup_left hd).mp hp
      have fromW (p : ℝ[X]) (hp : p∈augment U (f₂*g₂)) (hd : p.natDegree<12) : p∈U :=
        (pivot_slice_stable ru rv le_sup_left hd).mp hp
      have hlow : V≤P16 e := by
        intro p hp
        simpa only [mul_one] using ambient_products hV rows0 hp (program_contains hV.program initial_one)
      have hmid : U≤P16 e := augment_le hlow (ambient_products hV rows0 hf₁.mem hg₁.mem)
      have hh₂ := ambient_products hV rows0
        (fromU f₂ hf₂.mem (by omega)) (fromU g₂ hg₂.mem (by have := m₂.2.2.2.1; omega))
      exact ⟨V,e,s,rows0,rec0,size0,augment_le hmid hh₂,
        fun p hp hd => fromU p (fromW p hp (by omega)) (by omega)⟩

theorem upper_plane_funding {W b} (history : GateHistory (upperPlane b) W) :
    Funded W (gatePivots (upperPlane b)) 14 := by
  obtain ⟨V,e,s,hg,hr,hs,hsub,hlow⟩ := upper_witness history
  obtain ⟨f,_,gh,_,_⟩ := history.funded
  rw [pr12] at gh ⊢
  obtain ⟨w,rows,rec⟩ := ambient_rows hg hr
  let t₁ := recordRows s extraRows (f 12)
  let t := recordRows t₁ extraRows (f 16)
  have hk : ∀ j∈s, j∈t := (incl_record ..).trans (incl_record ..)
  have hcardE : extraRows.card=5 := by decide
  have hsize₁ : t₁.card ≤9 := (record_size ..).trans (by omega)
  have hsize : t.card ≤14 := (record_size ..).trans (by omega)
  refine ⟨f,t,gh,?_,hsize⟩
  intro i hi
  have diag (j : ℕ) (hj : j∈d12) : (f i).coeff j ∈ scalars t := by
    rw [gh.diagonal i hi j hj]
    split <;> simp
  by_cases hLo : i≤8
  · apply (hr.mono hk).recover hg (hlow _ (gh.stored i hi) ((gh.bound i hi).trans hLo))
    intro j hj
    exact diag j (Finset.mem_insert_of_mem (Finset.mem_insert_of_mem hj))
  apply (rec.mono hk).recover rows (hsub (gh.stored i hi))
  intro j hj
  by_cases h : j∈d12
  · exact diag _ h
  have he : T16 \ d12 = extraRows := by decide
  have hj' : j∈extraRows := he ▸ Finset.mem_sdiff.mpr ⟨hj,h⟩
  have hbig : i=12 ∨ i=16 := by
    simp only [d12,d16,D0,Finset.mem_insert,Finset.mem_singleton] at hi; omega
  rcases hbig with rfl|rfl
  · exact (scalars_mono (incl_record t₁ extraRows (f 16))) (record_known s (f 12) hj')
  exact record_known t₁ (f 16) hj'
def tail15 : GateWord := [(28,28,56),(16,16,28),(16,16,32)]
def tail19 : GateWord := [(32,24,56),(16,16,24),(16,16,32)]
def tail26 : GateWord := [(28,28,56),(16,12,24),(16,12,28)]
def upperResolved : Finset GateWord := {tail15++upperPlane 8,tail15++upperPlane 4,
  tail26++upperPlane 8,tail26++upperPlane 4}
def wordUnion56 (S : Finset GateWord) : Set (VectorAt 56) :=
  {x | ∃ l∈S, word56 l x}

theorem finite_history_family_thin (S : Finset GateWord)
    (hloss : ∀ l ∈ S, ∀ V, GateHistory l V → ∀ p∈V, p.natDegree=56 →
      ¬AlgebraicIndependent ℚ (fun i : Fin 57 => p.coeff i.val)) : Thin (wordUnion56 S) := by
  have hs (l : GateWord) : Semi (word56 l) :=
    (make_rows 56).zero.neg.and (history_semialgebraic l make_rows make_short)
  apply thin_of_dependent
  · exact ((Semi.all_finset S (p := fun l x => ¬word56 l x) fun l _ => (hs l).neg).neg).congr
      fun x => by
        classical
        simp [wordUnion56]
  rintro x ⟨l,hl,ht,V,hh,hp⟩
  have hd := natDegree_eq_of_le_of_coeff_ne_zero (make_height x) ht
  have h := hloss l hl V hh (make x) hp hd
  exact (show (fun i : Fin 57 => (make x).coeff i.val) = x from funext (make_get x)) ▸ h

theorem upper_four_no_independent {l : GateWord} (hl : l ∈ upperResolved) {V : Reg}
    (hg : GateHistory l V) {p : ℝ[X]} (hp : p∈V) (hd : p.natDegree=56) :
    ¬AlgebraicIndependent ℚ (fun i : Fin 57=>p.coeff i.val) := by
  intro hi
  have H (s : GateWord) (b : ℕ) (h : GateHistory (s++upperPlane b) V)
      (loss : 14+suffixCharge s (upperPlane b) + ((gatePivots (s++upperPlane b)).filter (fun i=>i≤56)).card < 57) : False := by
    have hf := continue_funding s (upperPlane b) (k:=14) (fun _ h=>upper_plane_funding h) h
    exact (not_le.mpr loss) (actual_end_test hf hp hd (by decide) hi).2
  simp only [upperResolved,Finset.mem_insert,Finset.mem_singleton] at hl
  rcases hl with rfl|rfl|rfl|rfl <;> exact H _ _ hg (by decide +kernel)

/-- The four upper-plane paths #15,#16,#26,#27 are absent from dominant
histories, even after arbitrary real specializations and limits. -/
theorem upper_four_closure_thin : Thin (wordUnion56 upperResolved) :=
  finite_history_family_thin upperResolved fun _ hl _ hh _ hp hd => upper_four_no_independent hl hh hp hd

#print axioms upper_plane_funding
#print axioms finite_history_family_thin
#print axioms upper_four_no_independent
#print axioms upper_four_closure_thin
end
end MF25.ChapterSix.RealHistory
end
