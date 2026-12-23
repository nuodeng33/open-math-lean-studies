module

public import StructureCompetition.Intrinsic.Infimum

/-! The recursively capped graphs of Step A are semialgebraic in every dimension. -/
@[expose] public section
namespace StructureCompetition.Intrinsic
open RealProjection
noncomputable section

abbrev Base (n : ℕ) := V (n+1) × AuxSpace (n+1)

lemma first_graph : Semi (fun w => w ∈ stepASet 0) := by
  have hx : IsPoly (fun w : Base 0 => w.1 0) := (poly_coord 0).comp PMap.fst
  have hy : IsPoly (fun w : Base 0 => w.2.2) := (PMap.snd.comp PMap.snd).scalar
  exact (((IsPoly.const (-1)).le hy).and (hy.le (IsPoly.const 1))).and
    ((((IsPoly.const 0).le hx).and (hy.eq (IsPoly.const 1))).or
      (((hx.le (IsPoly.const 0)).and (hy.eq (IsPoly.const (-1)))).or hx.zero))

lemma poly_init (n : ℕ) : PMap (initVec (n := n)) := by
  let L : V (n + 2) →ₗ[ℝ] V (n + 1) :=
    { toFun := initVec
      map_add' := by intros; rfl
      map_smul' := by intros; rfl }
  exact PMap.linear L

lemma graph_step (n : ℕ) (hs : Semi (fun w => w ∈ stepASet n)) :
    Semi (fun w => w ∈ stepASet (n+1)) := by
  have ha : PMap (fun w : Base (n+1) => w.2.1) := PMap.fst.comp PMap.snd
  have hu : IsPoly (fun w : Base (n+1) => lastCoord w.1) :=
    (poly_coord (Fin.last (n+1))).comp PMap.fst
  have hz : IsPoly (fun w : Base (n+1) => w.2.2) := (PMap.snd.comp PMap.snd).scalar
  have hn : IsPoly (fun w : Base (n+1) => -w.2.2) := by
    simpa only [zero_sub] using (IsPoly.const 0).sub hz
  have hp := ((poly_init n).comp (PMap.fst (F := AuxSpace (n+2)))).prod ha
  have hb := (balls_euclidean (n+1)).prod (balls_aux (n+1))
  have he : (stepASet n).Nonempty := ⟨_,stepAMark_mem n⟩
  have h₁ := ((IsPoly.const 0).le hu).and (hb.cap_graph hs he hp hz)
  have h₂ := (hu.le (IsPoly.const 0)).and (hb.cap_graph hs he hp hn)
  refine (((auxCube_semi _).preimage ha).and (h₁.or h₂)).congr ?_
  intro w
  simp only [stepASet,Set.mem_ofPred_eq,neg_eq_iff_eq_neg]

theorem step_semi : ∀ n, Semi (fun w => w ∈ stepASet n)
  | 0 => first_graph
  | n+1 => graph_step n (step_semi n)

end
end StructureCompetition.Intrinsic
