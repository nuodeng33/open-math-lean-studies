import FourPlaneMeasure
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
