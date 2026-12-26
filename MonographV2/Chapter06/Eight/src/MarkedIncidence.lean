import MarkedHistory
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
