module
public import Ch6Upper.Plane56Horizontal

@[expose] public section

/-! Images in the Euclidean metric of the 51 original base coordinates.
Keep the same three free low coefficients omitted on both sides. The
tilted membership test uses a moving quartic and a moving base. -/
namespace Ch6Upper.Plane56.QuarticData
open Set Polynomial MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
open StructureCompetition.RealProjection StructureCompetition.IsolatedGaps
noncomputable section
set_option maxHeartbeats 3500000
set_option maxRecDepth 24000

def idx (i : Fin 51) := if i.val=50 then 3 else i.val+5

theorem base_coord (i : Fin 51) : IsPoly (fun x : Base => x i) :=
  IsPoly.linear { toFun := fun x : Base => x i
                  map_add' := fun _ _ => rfl
                  map_smul' := fun _ _ => rfl }

theorem base_iff (p : Pol) (x : Base) :
    (∀ i, p.coeff (idx i) = x i) ↔ projectBase p = x := by
  have get (i : Fin 51) : (projectBase p) i = p.coeff (idx i) := by
    change (if i.val=50 then p.coeff 3 else p.coeff (i.val+5)) = _
    unfold idx
    split <;> rfl
  constructor
  · intro h
    exact PiLp.ext fun i => (get i).trans (h i)
  · rintro rfl i
    exact (get i).symm

variable {E : Type} [AddCommGroup E] [Module ℝ E]

theorem base_pred {z : E → Base} (hz : PMap z)
    {F : E → Pol} (hf : Rows F) :
    Semi (fun y => normalized (F y) ∧ projectBase (F y) = z y) := by
  refine (((hf 56).eq (.const 1)).and (hf 55).zero).and ?_
  have all : Semi (fun y => ∀ i, (F y).coeff (idx i) = z y i) :=
    Semi.all_finite fun i => (hf (idx i)).eq ((base_coord i).comp hz)
  exact all.congr fun y => base_iff (F y) (z y)

def hRow (l : HLabel) (w : Recording) : Pol :=
  horizontalOutput l (expandSource w)
def tRow (l : TLabel) (w : Recording) : Pol :=
  tiltedOutput l (expandSource w)

theorem horizontal_parameterization (x : Base) :
    x ∈ horizontalBases ↔ ∃ l w, normalized (hRow l w) ∧ projectBase (hRow l w) = x := by
  constructor
  · rintro ⟨_,⟨l,v,hn,rfl⟩,rfl⟩
    refine ⟨l,packSource v,?_⟩
    rw [hRow,(Horizontal.all_rows l).restore]
    exact ⟨hn,rfl⟩
  · rintro ⟨l,w,hn,rfl⟩
    exact ⟨project (hRow l w),⟨l,expandSource w,hn,rfl⟩,rfl⟩

theorem tilted_parameterization (x : Base) (a : ℝ) :
    pair x a ∈ rawTilted ↔
    ∃ l w, (normalized (tRow l w) ∧ projectBase (tRow l w) = x) ∧ (tRow l w).coeff 4 = a := by
  constructor
  · rintro ⟨l,v,hn,he⟩
    refine ⟨l,packSource v,?_⟩
    rw [tRow,(recorded_source_rows l).restore]
    exact ⟨⟨hn,congrArg (fun z : Full => z.fst) he⟩,congrArg (fun z : Full => z.snd) he⟩
  · rintro ⟨l,w,⟨hn,rfl⟩,rfl⟩
    exact ⟨l,expandSource w,hn,rfl⟩

theorem horizontal_semi : Semi (fun x : Base => x ∈ horizontalBases) := by
  classical
  let _ : Fintype HLabel :=
    ⟨{.h17,.h18,.h22,.h23,.h24,.h25,.h28,.h29,.h30,.h31,.h35,.h36,.h37,
      .h38,.h39,.h40,.h41,.h42,.h43,.h44,.h46},fun l => by cases l <;> simp⟩
  have s (l : HLabel) : Semi (fun x : Base × Recording =>
      normalized (hRow l x.2) ∧ projectBase (hRow l x.2) = x.1) :=
    base_pred PMap.fst (F:=fun x : Base × Recording => hRow l x.2)
      (fun i => ((Horizontal.all_rows l).poly i).comp PMap.snd)
  exact (Semi.some_finite fun l => (s l).exists_vector).congr
    fun x => (horizontal_parameterization x).symm

theorem tilted_semi : Semi (fun x : Base × ℝ => pair x.1 x.2 ∈ rawTilted) := by
  classical
  let _ : Fintype TLabel :=
    ⟨{.t32,.t45,.t47,.t48,.t49,.t52,.t53,.t54,.t55,.t56,.t57},fun l => by cases l <;> simp⟩
  let Z := (Base × ℝ) × Recording
  have s (l : TLabel) : Semi (fun x : Z =>
      (normalized (tRow l x.2) ∧ projectBase (tRow l x.2) = x.1.1) ∧
        (tRow l x.2).coeff 4 = x.1.2) := by
    have h : Rows (fun x : Z => tRow l x.2) :=
      fun i => ((recorded_source_rows l).poly i).comp PMap.snd
    have pf : PMap (fun x : Z => x.1) := PMap.fst
    have hbase : PMap (fun x : Z => x.1.1) := PMap.fst.comp pf
    have ht : PMap (fun x : Z => x.1.2) := PMap.snd.comp pf
    exact (base_pred hbase h).and ((h 4).eq ht.scalar)
  exact (Semi.some_finite fun l => (s l).exists_vector).congr
    fun x => (tilted_parameterization x.1 x.2).symm

#print axioms horizontal_parameterization
#print axioms tilted_parameterization
#print axioms horizontal_semi
#print axioms tilted_semi
end
end Ch6Upper.Plane56.QuarticData
