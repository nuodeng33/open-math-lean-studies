import Ch6Upper.Plane56SectionModel
import Ch6Upper.Plane56LargeReadout
import Ch6Upper.Plane56SectionTails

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

def edge (M : ℝ) := 64*(1+2^100*M)

theorem low_scale {M : ℝ} (hm : 0 ≤ M) (h : Upper) (hh : ∀ i, |h i| ≤ M)
    (a b : ℝ) (outside : edge M ^ 52 < |a| ∨ edge M ^ 53 < |b|) :
    let q := QuarticLine.sectionPoly (baseAt h b) a
    0 < lowSize q ∧ ∀ j : ℕ, 6 ≤ j → j ≤ 54 →
      |q.coeff j| ≤ (1/2^100)*(lowSize q/64)^(56-j) := by
  let x := baseAt h b
  let p := QuarticLine.sectionPoly x a
  have e4 : p.coeff 4 = a := QuarticLine.quartic x a
  have e3 : p.coeff 3 = b := by
    have hr : (if (50:Fin 51).val = 50 then p.coeff 3 else
        p.coeff ((50:Fin 51).val + 5)) = x 50 :=
      congrArg (fun z : Base => z 50) (QuarticLine.base_read x a)
    rw [ite_eq_left (by decide)] at hr
    exact hr.trans (show x 50 = b by
      change (if hi : (50:Fin 51).val < 50 then h ⟨_,hi⟩ else b) = b
      rw [dite_eq_right (by decide)])
  have le : edge M < lowSize p := by
    by_contra! fail
    have c4 : powerRoot (p.coeff 4) 52 ≤ edge M :=
      ((le_max_left _ _).trans (le_max_right _ _)).trans fail
    have c3 : powerRoot (p.coeff 3) 53 ≤ edge M :=
      ((le_max_right _ _).trans (le_max_right _ _)).trans fail
    rcases outside with out|out
    · have h4 := pow_le_pow_left₀ (show 0 ≤ powerRoot (p.coeff 4) 52 by
        unfold powerRoot; positivity) c4 52
      rw [root_power _ _ (by decide),e4] at h4
      exact out.not_ge h4
    · have h3 := pow_le_pow_left₀ (show 0 ≤ powerRoot (p.coeff 3) 53 by
        unfold powerRoot; positivity) c3 53
      rw [root_power _ _ (by decide),e3] at h3
      exact out.not_ge h3
  unfold edge at le
  have hpos : 0 ≤ 2^100*M := by positivity
  have large : 1+2^100*M ≤ lowSize p/64 := by linarith
  have small : ∀ j : ℕ, 6 ≤ j → j ≤ 54 →
      |p.coeff j| ≤ (1/2^100)*(lowSize p/64)^(56-j) := by
    intro j hj hd
    have high : |p.coeff j| ≤ M := by
      unfold p
      rw [QuarticLine.high_read _ _ _ (by omega) hd]
      change |if hi : j-5 < 50 then h ⟨j-5,hi⟩ else b| ≤ M
      rw [dite_eq_left (by omega : j-5 < 50)]
      exact hh _
    have hn : 1 ≤ lowSize p/64 := by linarith
    have hpow := le_self_pow₀ hn (show 56-j ≠ 0 by omega)
    refine high.trans ?_
    rw [one_div,← div_eq_inv_mul,le_div_iff₀ (by positivity)]
    linarith
  exact ⟨show 0 < lowSize p by linarith,small⟩

/-- With positive radii the feasible set need not be closed at zero.
Include radius zero in the auxiliary compact maximization problem. -/
theorem maximal_disk {S : Set Pt} {l u : ℝ} (op : IsOpen S) (ne : S.Nonempty)
    (compact : IsCompact (closure S)) (bounds : ∀ z ∈ S, z.2 ∈ Ioo l u) :
    0 < inradius S ∧ (∃ c ∈ S, disk c (inradius S) ⊆ S) ∧
      ∀ r ∈ radii S, r ≤ inradius S := by
  let V := ⋂ x ∈ Sᶜ, {q : Pt × ℝ | q.2^2 ≤ planeSq q.1 x}
  have vc : IsClosed V := by
    apply isClosed_iInter
    intro x
    apply isClosed_iInter
    intro _
    apply isClosed_le
    · fun_prop
    · unfold planeSq
      fun_prop
  let E := (closure S ×ˢ Icc 0 ((u-l)/2)) ∩ V
  have compactE : IsCompact E := (compact.prod isCompact_Icc).inter_right vc
  have place {r : ℝ} (fits : r ∈ radii S) : ∃ c : Pt, (c,r) ∈ E := by
    obtain ⟨hr,c,sub⟩ := id fits
    have center : c ∈ disk c r := by simp [disk,planeSq]; positivity
    refine ⟨c,⟨subset_closure (sub center),hr.le,diameter_bound bounds fits⟩,?_⟩
    apply mem_iInter₂.mpr
    intro x hx
    change r^2 ≤ planeSq c x
    exact le_of_not_gt fun strict => hx (sub (show x ∈ disk c r from strict))
  have neE : E.Nonempty := by
    obtain ⟨r,hr⟩ := has_disk op ne
    obtain ⟨c,hc⟩ := place hr
    exact ⟨(c,r),hc⟩
  obtain ⟨q,hq,top⟩ := compactE.exists_isMaxOn neE continuous_snd.continuousOn
  have best : inradius S ≤ q.2 := by
    apply csSup_le (has_disk op ne)
    intro r hr
    obtain ⟨c,hc⟩ := place hr
    exact top hc
  have pos := radius_positive op ne bounds
  have sub : disk q.1 (inradius S) ⊆ S := by
    intro z hz
    by_contra out
    have limit : q.2^2 ≤ planeSq q.1 z := mem_iInter₂.mp hq.2 z out
    exact (not_lt.mpr ((pow_le_pow_left₀ pos.le best 2).trans limit)) hz
  have here : q.1 ∈ disk q.1 (inradius S) := by
    simp [disk,planeSq]
    positivity
  exact ⟨pos,⟨q.1,sub here,sub⟩,
    fun _ hr => le_csSup (s:=radii S) ⟨(u-l)/2,fun _ h => diameter_bound bounds h⟩ hr⟩

#print axioms low_scale
#print axioms maximal_disk
end
end Ch6Upper.Plane56.Intervals

/-! Boundary contacts in the actual closed slices. Endpoints of a bounded
vertical projection are realized in the closure of the same missing component,
and the limit point is covered. The proof never selects an inverse program. -/
namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000

theorem boundary_contact {X : Type} [TopologicalSpace X] [LocallyConnectedSpace X]
    {K : Set X} (closed : IsClosed K) {x p : X}
    (limit : x ∈ closure (connectedComponentIn Kᶜ p))
    (out : x ∉ connectedComponentIn Kᶜ p) : x ∈ K := by
  by_contra miss
  have center : x ∈ connectedComponentIn Kᶜ x := mem_connectedComponentIn miss
  obtain ⟨z,hz,other⟩ :=
    mem_closure_iff.mp limit _ closed.isOpen_compl.connectedComponentIn center
  apply out
  rw [(connectedComponentIn_eq other).trans (connectedComponentIn_eq hz).symm]
  exact center

theorem horizontal_contacts {h : Upper} {b : ℝ} (hb : b ∉ horizSlice h) :
    sInf (vacancy h b) ∈ horizSlice h ∧ sSup (vacancy h b) ∈ horizSlice h := by
  obtain ⟨eq,lt⟩ := horizontal_interval hb
  have closed : closure (vacancy h b) = Icc (sInf (vacancy h b)) (sSup (vacancy h b)) :=
    (congrArg closure eq).trans (closure_Ioo lt.ne)
  have endpts : Icc (sInf (vacancy h b)) (sSup (vacancy h b)) ⊆ closure (vacancy h b) := closed.ge
  have inside' : vacancy h b ⊆ Ioo (sInf (vacancy h b)) (sSup (vacancy h b)) := eq.le
  constructor
  · apply boundary_contact (horizontal_closed h) (p:=b)
    · exact endpts (left_mem_Icc.mpr lt.le)
    · intro inside
      have bad : sInf (vacancy h b) ∈ Ioo (sInf (vacancy h b)) (sSup (vacancy h b)) :=
        inside' inside
      exact (lt_irrefl _) bad.1
  · apply boundary_contact (horizontal_closed h) (p:=b)
    · exact endpts (right_mem_Icc.mpr lt.le)
    · intro inside
      have bad : sSup (vacancy h b) ∈ Ioo (sInf (vacancy h b)) (sSup (vacancy h b)) :=
        inside' inside
      exact (lt_irrefl _) bad.2

def touches (K S : Set Pt) (t : ℝ) := ∃ z ∈ closure S, z ∈ K ∧ z.2 = t

theorem contacted_interval {K S : Set Pt} (closed : IsClosed K) {p : Pt}
    (comp : connectedComponentIn Kᶜ p = S) (compact : IsCompact (closure S))
    {l r : ℝ} (interval : Prod.snd '' S = Ioo l r) (lt : l < r) :
    touches K S l ∧ touches K S r := by
  have projected : Icc l r ⊆ Prod.snd '' closure S := by
    rw [← closure_Ioo lt.ne,← interval]
    exact closure_minimal (image_mono subset_closure) (compact.image continuous_snd).isClosed
  have touch (t : ℝ) (mem : t ∈ Icc l r) (out : t ∉ Ioo l r) : touches K S t := by
    obtain ⟨z,hz,he⟩ := projected mem
    refine ⟨z,hz,?_,he⟩
    apply boundary_contact closed (p:=p)
    · rw [comp]
      exact hz
    · rw [comp]
      exact fun inside => out (interval ▸ (show t ∈ Prod.snd '' S from ⟨z,inside,he⟩))
  exact ⟨touch l (left_mem_Icc.mpr lt.le) (fun h => (lt_irrefl _) h.1),
    touch r (right_mem_Icc.mpr lt.le) (fun h => (lt_irrefl _) h.2)⟩

theorem joint_closed (h : Upper) : IsClosed (jointSlice h) :=
  isClosed_closure.preimage (continuous_atPlane_joint.comp (continuous_const.prodMk continuous_id))

theorem piece_contacts {h : Upper} {p : Pt} {b l r : ℝ}
    (compact : IsCompact (closure (chamber h p)))
    (interval : overlap h p b = Ioo l r) (lt : l < r) :
    touches (jointSlice h) (piece h p b) l ∧ touches (jointSlice h) (piece h p b) r := by
  have ne : (overlap h p b).Nonempty := by rw [interval];exact nonempty_Ioo.mpr lt
  obtain ⟨z,hz⟩ := (piece_overlap h p b).mpr ne
  have sub : piece h p b ⊆ chamber h p := inter_subset_left
  exact contacted_interval (joint_closed h) (component_at_member hz).2
    (compact.of_isClosed_subset isClosed_closure (closure_mono sub))
    ((piece_projection h p b).trans interval) lt

theorem vertices_of_exterior {h : Upper} {b η : ℝ} (hη : 0 ≤ η)
    (fail : ¬sourceHorizontal h b η) {R : ℝ}
    (ext : ∀ a : ℝ, R < |a| → atPlane h (a,b) ∈ closure rawTilted) :
    (∃ i, ¬BddBelow (vertexInterval h b η i)) ∧ (∃ i, ¬BddAbove (vertexInterval h b η i)) := by
  let I := vertexInterval h b η
  obtain ⟨_,bound⟩ := source_uniform_finite
  let _ := (bound h η).1
  have hit (a : ℝ) (ha : R < |a|) : a ∈ ⋃ i, I i :=
    ((component_intervals_iff h a b η hη).mp
      (by rw [Metric.infDist_zero_of_mem (ext a ha)];exact hη)).resolve_left fail
  constructor
  · by_contra! bounded
    have low := (finite_univ.bddBelow_biUnion (S:=I)).2 fun i _ => bounded i
    rw [biUnion_univ] at low
    obtain ⟨m,hm⟩ := low
    let x := min m (-R)-1
    have hx : x < m := (sub_one_lt _).trans_le (min_le_left ..)
    have hr : x < -R := (sub_one_lt _).trans_le (min_le_right ..)
    exact hx.not_ge (hm (hit x (by linarith only [hr,neg_le_abs x])))
  · by_contra! bounded
    have high := (finite_univ.bddAbove_biUnion (S:=I)).2 fun i _ => bounded i
    rw [biUnion_univ] at high
    obtain ⟨m,hm⟩ := high
    let x := max m R + 1
    have hx : m < x := (le_max_left ..).trans_lt (lt_add_one _)
    have hr : R < x := (le_max_right ..).trans_lt (lt_add_one _)
    exact hx.not_ge (hm (hit x (hr.trans_le (le_abs_self x))))

#print axioms boundary_contact
#print axioms horizontal_contacts
#print axioms contacted_interval
#print axioms piece_contacts
#print axioms vertices_of_exterior
end
end Ch6Upper.Plane56.Intervals
