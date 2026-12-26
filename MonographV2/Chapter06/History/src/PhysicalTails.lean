import PhysicalChain
import Exterior55
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Metric MF25.ChapterSix.Quartic Dilation55
noncomputable section
/-- Exterior hit provides both nonempty tails; N finite and the path criterion
do not depend on that hypothesis. Partition labels are the original components. -/
theorem source_two_sided_gap {h:Upper} {b η:ℝ} (hη:0≤η)
    (ext : ∃ R:ℝ,∀ a:ℝ,R< |a|→atPlane h (a,b)∈closure rawTilted)
    (miss:η<eL56 (baseAt h b)) :
    ∃ S:Set (ConnectedComponents (Eligible h η)),
      let L := ⋃c∈S,vertexInterval h b η c
      let U := ⋃c∈Sᶜ,vertexInterval h b η c
      L.Nonempty ∧ U.Nonempty ∧ BddAbove L ∧ BddBelow U ∧ sSup L<sInf U := by
  let I:=vertexInterval h b η
  have hh:=not_le.mpr miss
  rw [source_threshold_graph h b η hη,not_or] at hh
  obtain ⟨R,hR⟩:=ext
  obtain ⟨_,hu⟩:=source_uniform_finite
  let _ := (hu h η).1
  have hit (a:ℝ) (ha:R< |a|): a∈⋃c,I c :=
    ((component_intervals_iff h a b η hη).mp (by rw [infDist_zero_of_mem (hR a ha)];exact hη)).resolve_left hh.1
  have lo : ∃c,¬BddBelow (I c) := by
    by_contra! all
    have hb := (finite_univ.bddBelow_biUnion (S:=I)).2 (fun c _=>all c)
    rw [biUnion_univ] at hb
    obtain ⟨m,hm⟩:=hb
    let x:=min m (-R)-1
    have hx:x<m := sub_one_lt _ |>.trans_le (min_le_left ..)
    have hxr:x< -R := sub_one_lt _ |>.trans_le (min_le_right ..)
    have hxa:R< |x| := by linarith only [hxr,neg_le_abs x]
    exact hx.not_ge (hm (hit x hxa))
  have hi : ∃c,¬BddAbove (I c) := by
    by_contra! all
    have hb := (finite_univ.bddAbove_biUnion (S:=I)).2 (fun c _=>all c)
    rw [biUnion_univ] at hb
    obtain ⟨m,hm⟩:=hb
    let x:=max m R+1
    have hx:m<x := (le_max_left ..).trans_lt (lt_add_one _)
    have hxr:R<x := (le_max_right ..).trans_lt (lt_add_one _)
    exact hx.not_ge (hm (hit x (hxr.trans_le (le_abs_self x))))
  exact finite_interval_gap I
    (fun c=>(source_interval_components h b η hη hh.1 (Quotient.out c)).1)
    (fun c=>(source_interval_components h b η hη hh.1 (Quotient.out c)).2) lo hi hh.2
theorem source_gap_of_55_seeds (hp:TwoLocalQuartics) (h:Upper) (b η:ℝ) (hη:0≤η)
    (miss:η<eL56 (baseAt h b)) :
    ∃ S:Set (ConnectedComponents (Eligible h η)),
      let L := ⋃c∈S,vertexInterval h b η c
      let U := ⋃c∈Sᶜ,vertexInterval h b η c
      L.Nonempty ∧ U.Nonempty ∧ BddAbove L ∧ BddBelow U ∧ sSup L<sInf U := by
  classical
  let x:=baseAt h b
  let M:=∑i:Fin 51, |x i|
  have hm (i:Fin 51):|x i|≤M := Finset.single_le_sum (f:=fun j:Fin 51=>|x j|) (fun j _=>abs_nonneg _) (Finset.mem_univ i)
  obtain ⟨R,_,he⟩:=exterior55_of_two_local_quartics hp M
  exact source_two_sided_gap hη ⟨R,fun a ha=>subset_closure (he x hm a ha)⟩ miss
#print axioms source_two_sided_gap
#print axioms source_gap_of_55_seeds
end
end MF25.ChapterSix.HistoryJets.Oriented
