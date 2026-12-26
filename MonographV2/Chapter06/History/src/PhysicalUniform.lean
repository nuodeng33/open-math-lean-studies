import StructureCompetition.SemiGeometry.Relative
import SourceGraph
import UniformComponents
import ActualSourceThreshold
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Polynomial MF25.ChapterSix.Quartic StructureCompetition.RealProjection
open StructureCompetition.SemiGeometry MF25.ChapterSix.FiberCount
noncomputable section
private theorem graph_semi (l:TLabel) : Semi (fun x:Data×Recording =>
    rawLineGraph (tiltedOutput l (expandSource x.2)) (quart (expandSource x.2)) x.1) := by
  let E:=Data×Recording
  have f (j:ℕ): IsPoly (fun x:E=>(tiltedOutput l (expandSource x.2)).coeff j) :=
    ((recorded_source_rows l).poly j).comp PMap.snd
  have t:IsPoly (fun x:E=>(quart (expandSource x.2)).coeff 3) := (source_quartic_rows.poly 3).comp PMap.snd
  have h (i:Fin 50):IsPoly (fun x:E=>x.1.1 i) := ((PMap.proj i).comp (PMap.fst.comp PMap.fst)).scalar
  have p:IsPoly (fun x:E=>x.1.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.fst)).scalar
  have q:IsPoly (fun x:E=>x.1.2.2.1) := (PMap.fst.comp (PMap.snd.comp (PMap.snd.comp PMap.fst))).scalar
  have c:IsPoly (fun x:E=>x.1.2.2.2) := (PMap.snd.comp (PMap.snd.comp (PMap.snd.comp PMap.fst))).scalar
  refine (((f 56).eq (.const 1)).and (f 55).zero).and ?_
  refine (Semi.all_finite fun i=>(h i).eq (f (i.val+5))).and (q.positive.and ?_)
  have nt:IsPoly (fun x:E=> -(quart (expandSource x.2)).coeff 3) := by simpa only [zero_sub] using (IsPoly.const 0).sub t
  exact (p.eq (nt.mul q)).and ((((p.pow 2).add (q.pow 2)).eq (.const 1)).and
    (c.eq ((p.mul (f 4)).add (q.mul (f 3)))))
theorem sourceNormals_semi : Semi (fun d=>d∈sourceNormals) := by
  classical
  let _ : Fintype TLabel :=
    ⟨{.t32,.t45,.t47,.t48,.t49,.t52,.t53,.t54,.t55,.t56,.t57},fun l=>by cases l <;> simp⟩
  exact semi_closure ((Semi.some_finite (fun l=>(graph_semi l).exists_vector)).congr
    fun d=>(mem_source_image d).symm)
theorem source_uniform_finite : ∃ N:ℕ,∀ (h:Upper) (η:ℝ),
    Finite (ConnectedComponents (sourceNormals ∩ nonhorizontal h η : Set Data)) ∧
    Nat.card (ConnectedComponents (sourceNormals ∩ nonhorizontal h η : Set Data)) ≤ N := by
  let E:=(Upper×ℝ)×Data
  let S:Set E:={x|x.2∈sourceNormals ∧ upperSq x.1.1 x.2.1≤x.1.2^2 ∧ x.2.2.1≠0}
  have hh (i:Fin 50) : IsPoly (fun x:E=>x.1.1 i) := ((PMap.proj i).comp (PMap.fst.comp PMap.fst)).scalar
  have hk (i:Fin 50) : IsPoly (fun x:E=>x.2.1 i) := ((PMap.proj i).comp (PMap.fst.comp PMap.snd)).scalar
  have hp : IsPoly (fun x:E=>x.2.2.1) := (PMap.fst.comp (PMap.snd.comp PMap.snd)).scalar
  have he : IsPoly (fun x:E=>x.1.2) := (PMap.snd.comp PMap.fst).scalar
  have hdis : IsPoly (fun x:E=>upperSq x.1.1 x.2.1) := IsPoly.sum Finset.univ (fun i _ => ((hh i).sub (hk i)).pow 2)
  have hs:Semi (fun x=>x∈S) := (sourceNormals_semi.preimage PMap.snd).and
    ((hdis.le (he.pow 2)).and hp.zero.neg)
  obtain ⟨N,hN⟩:=uniform_fiber_component_bound S hs
  refine ⟨N,fun h η=>?_⟩
  have eq:Above S (h,η) = sourceNormals ∩ nonhorizontal h η := by
    ext d
    change (_∧_∧_) ↔ _∧_∧_∧_
    constructor
    · intro a;exact ⟨a.1,sourceNormals_subset a.1,a.2⟩
    · intro a;exact ⟨a.1,a.2.2⟩
  rw [←eq]; exact hN (h,η)
#print axioms sourceNormals_semi
#print axioms source_uniform_finite
end
end MF25.ChapterSix.HistoryJets.Oriented
