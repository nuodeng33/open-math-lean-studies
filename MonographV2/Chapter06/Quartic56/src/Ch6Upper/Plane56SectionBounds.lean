import Ch6Upper.Plane56SectionEndpoints
import Ch6Upper.Plane56SectionOriginal
import Ch6Upper.Plane56CanonicalLift
import Ch6Upper.Plane56LiftAll

/-! Fix only the 50 high coefficients. Both low coordinates vary freely
here, so a compactness result with a bounded cubic coordinate as a hypothesis
would not suffice. The same exterior test controls both directions. -/
namespace Ch6Upper.Plane56.Intervals
open Set Polynomial JetWords.LowPlane
open MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 3400000
set_option maxRecDepth 24000

theorem plane_exterior {M : ℝ} (hm : 0 ≤ M) (h : Upper) (hh : ∀ i, |h i| ≤ M)
    (a b : ℝ) (outside : edge M ^ 52 < |a| ∨ edge M ^ 53 < |b|) :
    atPlane h (a,b) ∈ rawTilted := by
  obtain ⟨hs,small⟩ := low_scale hm h hh a b outside
  exact QuarticLine.trace_on_line
    (regular_three_coordinates (QuarticLine.centered (baseAt h b) a) hs small).1

def highSize (h : Upper) := ∑ i : Fin 50, |h i|
def limits (h : Upper) :=
  Icc (-(edge (highSize h)^52)) (edge (highSize h)^52) ×ˢ
  Icc (-(edge (highSize h)^53)) (edge (highSize h)^53)

theorem high_bound (h : Upper) : 0 ≤ highSize h ∧ ∀ i, |h i| ≤ highSize h :=
  ⟨Finset.sum_nonneg (fun _ _ => abs_nonneg _),fun i => Finset.single_le_sum
    (f:=fun j : Fin 50 => |h j|) (fun _ _ => abs_nonneg _) (Finset.mem_univ i)⟩

theorem entire_miss_bounded (h : Upper) : (tiltSlice h)ᶜ ⊆ limits h := by
  rintro ⟨a,b⟩ miss
  obtain ⟨nonneg,small⟩ := high_bound h
  have ha : |a| ≤ edge (highSize h)^52 :=
    le_of_not_gt fun out => miss (subset_closure (plane_exterior nonneg h small a b (Or.inl out)))
  have hb : |b| ≤ edge (highSize h)^53 :=
    le_of_not_gt fun out => miss (subset_closure (plane_exterior nonneg h small a b (Or.inr out)))
  exact ⟨abs_le.mp ha,abs_le.mp hb⟩

theorem chamber_compact (h : Upper) (p : Pt) : IsCompact (closure (chamber h p)) := by
  have compact : IsCompact (limits h) := isCompact_Icc.prod isCompact_Icc
  have sub : chamber h p ⊆ limits h :=
    (connectedComponentIn_subset (tiltSlice h)ᶜ p).trans (entire_miss_bounded h)
  exact compact.of_isClosed_subset isClosed_closure (closure_minimal sub compact.isClosed)

theorem bounded_chamber (h : Upper) (p : Pt) : Bornology.IsBounded (chamber h p) :=
  (chamber_compact h p).isBounded.subset subset_closure

theorem bounded_projection (h : Upper) (p : Pt) :
    BddBelow (projection h p) ∧ BddAbove (projection h p) := by
  have hb : projection h p ⊆ Icc (-(edge (highSize h)^53)) (edge (highSize h)^53) := by
    rintro _ ⟨z,hz,rfl⟩
    exact (entire_miss_bounded h (connectedComponentIn_subset (tiltSlice h)ᶜ p hz)).2
  exact ⟨bddBelow_Icc.mono hb,bddAbove_Icc.mono hb⟩

theorem projected_interval {h : Upper} {p : Pt} (hp : p ∉ tiltSlice h) :
    projection h p = Ioo (sInf (projection h p)) (sSup (projection h p)) ∧
    sInf (projection h p) < sSup (projection h p) := by
  obtain ⟨op,conn⟩ := projection_properties h p
  obtain ⟨lo,hi⟩ := bounded_projection h p
  exact open_interval op conn ⟨p.2,p,mem_connectedComponentIn hp,rfl⟩ lo hi

theorem overlap_interval {h : Upper} {p : Pt} {b : ℝ} (ne : (overlap h p b).Nonempty) :
    overlap h p b = Ioo (sInf (overlap h p b)) (sSup (overlap h p b)) ∧
    sInf (overlap h p b) < sSup (overlap h p b) := by
  obtain ⟨lo,hi⟩ := bounded_projection h p
  have op : IsOpen (overlap h p b) := (projection_properties h p).1.inter (vacancy_properties h b).1
  have conn : IsPreconnected (overlap h p b) := by
    rw [← piece_projection]
    exact (piece_properties h p b).2.isPreconnected.image Prod.snd continuous_snd.continuousOn
  exact open_interval op conn ne (lo.mono inter_subset_left) (hi.mono inter_subset_left)

theorem endpoint_condition {h : Upper} {p : Pt} (hp : p ∉ tiltSlice h) :
    (∀ b, ¬ (overlap h p b).Nonempty) ↔
    ∃ u ∈ horizSlice h, Icc (sInf (projection h p)) (sSup (projection h p)) ⊆
      connectedComponentIn (horizSlice h) u := by
  obtain ⟨proj,lt⟩ := projected_interval hp
  have eq : closure (projection h p) = Icc (sInf (projection h p)) (sSup (projection h p)) :=
    (congrArg closure proj).trans (closure_Ioo lt.ne)
  rw [no_overlap_iff_one_component hp,eq]

theorem same_component {h : Upper} {p : Pt} (hp : p ∉ tiltSlice h) :
    (∀ b, ¬ (overlap h p b).Nonempty) ↔
      sInf (projection h p) ∈ horizSlice h ∧
      sSup (projection h p) ∈ connectedComponentIn (horizSlice h) (sInf (projection h p)) := by
  have le := (projected_interval hp).2.le
  rw [endpoint_condition hp]
  constructor
  · rintro ⟨u,_,sub⟩
    have left := sub (left_mem_Icc.mpr le)
    exact ⟨connectedComponentIn_subset _ _ left,
      (connectedComponentIn_eq left) ▸ sub (right_mem_Icc.mpr le)⟩
  · rintro ⟨left,right⟩
    exact ⟨_,left,isPreconnected_connectedComponentIn.ordConnected.out
      (mem_connectedComponentIn left) right⟩

theorem projected_contacts {h : Upper} {p : Pt} (hp : p ∉ tiltSlice h) :
    touches (tiltSlice h) (chamber h p) (sInf (projection h p)) ∧
    touches (tiltSlice h) (chamber h p) (sSup (projection h p)) := by
  obtain ⟨eq,lt⟩ := projected_interval hp
  exact contacted_interval (tilt_closed h) (p:=p) (S:=chamber h p) rfl (chamber_compact h p) eq lt

theorem overlap_contacts {h : Upper} {p : Pt} {b : ℝ} (ne : (overlap h p b).Nonempty) :
    touches (jointSlice h) (piece h p b) (sInf (overlap h p b)) ∧
    touches (jointSlice h) (piece h p b) (sSup (overlap h p b)) := by
  obtain ⟨eq,lt⟩ := overlap_interval ne
  exact piece_contacts (chamber_compact h p) eq lt

theorem inradius_bounds {h : Upper} {p : Pt} {b : ℝ} (ne : (overlap h p b).Nonempty) :
    let d := sSup (projection h p)-sInf (projection h p)
    let w := sSup (overlap h p b)-sInf (overlap h p b)
    0 < d ∧ 0 < w ∧ 0 < inradius (chamber h p) ∧ 0 < inradius (piece h p b) ∧
      inradius (chamber h p) / d * w ≤ inradius (piece h p b) ∧
      inradius (piece h p b) ≤ min (inradius (chamber h p)) (w/2) := by
  obtain ⟨_,⟨z,hz,_⟩,_⟩ := id ne
  have hp : p ∈ (tiltSlice h)ᶜ := connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩
  obtain ⟨proj,d⟩ := projected_interval hp
  obtain ⟨ov,w⟩ := overlap_interval ne
  exact ⟨sub_pos.mpr d,sub_pos.mpr w,actual_inradius (chamber_compact h p) proj ov ne⟩

theorem attained_radii {h : Upper} {p : Pt} {b : ℝ} (ne : (overlap h p b).Nonempty) :
    (∃ c ∈ chamber h p, disk c (inradius (chamber h p)) ⊆ chamber h p) ∧
    (∃ q ∈ piece h p b, disk q (inradius (piece h p b)) ⊆ piece h p b) := by
  have neT := (piece_overlap h p b).mpr ne
  have sub : piece h p b ⊆ chamber h p := inter_subset_left
  have neS := neT.mono sub
  have hp : p ∈ (tiltSlice h)ᶜ := connectedComponentIn_nonempty_iff.mp neS
  have cp := chamber_compact h p
  have cpT := cp.of_isClosed_subset isClosed_closure (closure_mono sub)
  have ps := (projected_interval hp).1
  have pt := (piece_projection h p b).trans (overlap_interval ne).1
  have boundS : ∀ z ∈ chamber h p, z.2 ∈ Ioo (sInf (projection h p)) (sSup (projection h p)) :=
    fun z hz => ps.le (show z.2 ∈ projection h p from ⟨z,hz,rfl⟩)
  have boundT : ∀ z ∈ piece h p b, z.2 ∈ Ioo (sInf (overlap h p b)) (sSup (overlap h p b)) :=
    fun z hz => pt.le (show z.2 ∈ Prod.snd '' piece h p b from ⟨z,hz,rfl⟩)
  exact ⟨(maximal_disk (chamber_properties h p).1 neS cp boundS).2.1,
    (maximal_disk (piece_properties h p b).1 neT cpT boundT).2.1⟩

theorem graph_gap_iff {h : Upper} {b η : ℝ} (hη : 0 ≤ η) :
    η < eL56 (baseAt h b) ↔
    ∃ l r : ℝ, l < r ∧ (∀ a ≤ l, lineDistance h b a ≤ η) ∧
      (∃ i, l ∈ vertexInterval h b η i) ∧ (∃ i, r ∈ vertexInterval h b η i) ∧
      lineDistance h b l = η ∧ lineDistance h b r = η ∧
      ∀ a ∈ Ioo l r, η < lineDistance h b a := by
  constructor
  · intro miss
    obtain ⟨hm,hh⟩ := high_bound h
    exact first_physical_gap hη ⟨edge (highSize h)^52,fun a out =>
      subset_closure (plane_exterior hm h hh a b (Or.inl out))⟩ miss
  · rintro ⟨l,r,lt,_,_,_,_,_,gap⟩
    obtain ⟨a,ha,hb⟩ := exists_between lt
    exact (gap a ⟨ha,hb⟩).trans_le (le_ciSup (eL56_bounded _) a)

theorem left_component {h : Upper} {b η : ℝ} (hη : 0 ≤ η)
    (miss : η < eL56 (baseAt h b)) :
    ∃ l r : ℝ, l < r ∧
      connectedComponentIn {x | lineDistance h b x ≤ η} l = Iic l ∧
      lineDistance h b l = η ∧ lineDistance h b r = η ∧
      ∀ x ∈ Ioo l r, η < lineDistance h b x := by
  obtain ⟨l,r,lt,left,_,_,hl,hr,gap⟩ := (graph_gap_iff hη).mp miss
  refine ⟨l,r,lt,?_,hl,hr,gap⟩
  let C := {x | lineDistance h b x ≤ η}
  have hlC : l ∈ C := hl.le
  have below : Iic l ⊆ C := fun x hx => left x hx
  refine Subset.antisymm ?_ (isPreconnected_Iic.subset_connectedComponentIn self_mem_Iic below)
  intro x hx
  change x ≤ l
  apply le_of_not_gt
  intro lx
  obtain ⟨a,ha,hm⟩ := exists_between (lt_min lx lt)
  have hmem : a ∈ connectedComponentIn C l :=
    isPreconnected_connectedComponentIn.ordConnected.out (mem_connectedComponentIn hlC) hx
      ⟨ha.le,(lt_min_iff.mp hm).1.le⟩
  have covered : lineDistance h b a ≤ η := connectedComponentIn_subset C l hmem
  exact (gap a ⟨ha,(lt_min_iff.mp hm).2⟩).not_ge covered

theorem unbounded_vertices {h : Upper} {b η : ℝ} (hη : 0 ≤ η)
    (fail : ¬sourceHorizontal h b η) :
    (∃ i, ¬BddBelow (vertexInterval h b η i)) ∧ (∃ i, ¬BddAbove (vertexInterval h b η i)) := by
  obtain ⟨hm,hh⟩ := high_bound h
  exact vertices_of_exterior hη fail (R:=edge (highSize h)^52)
    fun a out => subset_closure (plane_exterior hm h hh a b (Or.inl out))

theorem uniform_incidence :
    ∃ N : ℕ, ∀ (h : Upper) (b η : ℝ), 0 ≤ η →
      ComponentCount (tiltSlice h)ᶜ N ∧ ComponentCount (horizSlice h)ᶜ N ∧
      ComponentCount (jointSlice h)ᶜ N ∧ ComponentCount (Eligible h η) N ∧
      (eL56 (baseAt h b) ≤ η ↔ sourceHorizontal h b η ∨ tailPath (vertexInterval h b η)) ∧
      (¬sourceHorizontal h b η → ∀ i,
        IsClosed (vertexInterval h b η i) ∧ (vertexInterval h b η i).OrdConnected) ∧
      (η < eL56 (baseAt h b) → ∃ l r : ℝ, l < r ∧
        connectedComponentIn {x | lineDistance h b x ≤ η} l = Iic l ∧
        lineDistance h b l = η ∧ lineDistance h b r = η ∧
        ∀ x ∈ Ioo l r, η < lineDistance h b x) := by
  obtain ⟨N,bounded⟩ := uniform_four_bounds
  refine ⟨N,fun h b η hη => ?_⟩
  obtain ⟨ht,hh,hj,hc⟩ := bounded h η
  exact ⟨ht,hh,hj,hc,source_threshold_graph h b η hη,
    fun fail i => source_interval_components h b η hη fail (Quotient.out i),
    fun miss => left_component hη miss⟩

/-- A witness records only actual missing components of the closed slices.
It neither postulates nor requires any parametrization of inverse programs. -/
structure OverlapWitness (h : Upper) (p : Pt) (b : ℝ) : Prop where
  missing_tilt : p ∉ tiltSlice h
  missing_horizontal : b ∉ horizSlice h
  meet : (overlap h p b).Nonempty
  interval_tilt : projection h p = Ioo (sInf (projection h p)) (sSup (projection h p))
  interval_horizontal : vacancy h b = Ioo (sInf (vacancy h b)) (sSup (vacancy h b))
  interval_overlap : overlap h p b = Ioo (sInf (overlap h p b)) (sSup (overlap h p b))
  component : ∀ z ∈ piece h p b, z ∉ jointSlice h ∧
    connectedComponentIn (jointSlice h)ᶜ z = piece h p b
  estimate :
    let d := sSup (projection h p)-sInf (projection h p)
    let w := sSup (overlap h p b)-sInf (overlap h p b)
    0 < d ∧ 0 < w ∧ 0 < inradius (chamber h p) ∧ 0 < inradius (piece h p b) ∧
      inradius (chamber h p) / d * w ≤ inradius (piece h p b) ∧
      inradius (piece h p b) ≤ min (inradius (chamber h p)) (w/2)

theorem witness_of_overlap {h : Upper} {p : Pt} {b : ℝ} (ne : (overlap h p b).Nonempty) :
    OverlapWitness h p b := by
  obtain ⟨y,⟨z,hz,_⟩,hy⟩ := id ne
  have hp : p ∈ (tiltSlice h)ᶜ := connectedComponentIn_nonempty_iff.mp ⟨z,hz⟩
  have hb : b ∈ (horizSlice h)ᶜ := connectedComponentIn_nonempty_iff.mp ⟨y,hy⟩
  exact ⟨hp,hb,ne,(projected_interval hp).1,(horizontal_interval hb).1,(overlap_interval ne).1,
    fun _ inside => component_at_member inside,inradius_bounds ne⟩

theorem degree56_overlap_geometry :
    (TypicalCost.H 8 56).Nonempty ↔ ∃ (h : Upper) (p : Pt) (b : ℝ), OverlapWitness h p b := by
  rw [degree56_gap_iff_overlap]
  constructor
  · rintro ⟨h,p,b,ne⟩
    exact ⟨h,p,b,witness_of_overlap ne⟩
  · rintro ⟨h,p,b,w⟩
    exact ⟨h,p,b,w.meet⟩

#print axioms degree56_overlap_geometry
#print axioms projected_contacts
#print axioms overlap_contacts
#print axioms unbounded_vertices
#print axioms left_component
#print axioms uniform_incidence
#print axioms plane_exterior
#print axioms entire_miss_bounded
#print axioms chamber_compact
#print axioms bounded_chamber
#print axioms projected_interval
#print axioms overlap_interval
#print axioms endpoint_condition
#print axioms same_component
#print axioms attained_radii
#print axioms inradius_bounds
#print axioms graph_gap_iff
end
end Ch6Upper.Plane56.Intervals
