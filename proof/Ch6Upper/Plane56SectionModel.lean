module
public import Hist56.PhysicalChain
public import Mathlib.Topology.Connected.LocallyConnected
public import Mathlib.Topology.Order.IntermediateValue
public import Mathlib.Analysis.Convex.Topology
public import Ch6Upper.Plane56BaseData
public import Mathlib.Topology.Algebra.Order.Archimedean

@[expose] public section

/-! Section 6.9. All three slices are taken after joint closure.
No sign or existence assumption on a common gap is made. -/
namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 2000000
set_option maxRecDepth 20000

def chamber (h : Upper) (p : Pt) := connectedComponentIn (tiltSlice h)ᶜ p
def projection (h : Upper) (p : Pt) := Prod.snd '' chamber h p
def vacancy (h : Upper) (b : ℝ) := connectedComponentIn (horizSlice h)ᶜ b
def overlap (h : Upper) (p : Pt) (b : ℝ) := projection h p ∩ vacancy h b
def piece (h : Upper) (p : Pt) (b : ℝ) := chamber h p ∩ Prod.snd ⁻¹' vacancy h b

theorem tilt_closed (h : Upper) : IsClosed (tiltSlice h) :=
  isClosed_closure.preimage (continuous_atPlane_joint.comp (continuous_const.prodMk continuous_id))

theorem horizontal_closed (h : Upper) : IsClosed (horizSlice h) := by
  apply isClosed_closure.preimage
  unfold baseAt
  apply (PiLp.continuous_toLp 2 (fun _ : Fin 51 => ℝ)).comp
  apply continuous_pi
  intro i
  by_cases hi : i.val < 50
  · simp only [hi, ↓reduceDIte]
    exact continuous_const
  · simp only [hi, ↓reduceDIte]
    exact continuous_id

theorem chamber_properties (h : Upper) (p : Pt) :
    IsOpen (chamber h p) ∧ Convex ℝ (chamber h p) :=
  ⟨(tilt_closed h).isOpen_compl.connectedComponentIn, normalized_degree56_tilt_chamber h p⟩

theorem vacancy_properties (h : Upper) (b : ℝ) :
    IsOpen (vacancy h b) ∧ Convex ℝ (vacancy h b) :=
  ⟨(horizontal_closed h).isOpen_compl.connectedComponentIn,
    isPreconnected_connectedComponentIn.ordConnected.convex⟩

theorem projection_properties (h : Upper) (p : Pt) :
    IsOpen (projection h p) ∧ IsPreconnected (projection h p) :=
  ⟨isOpenMap_snd _ (chamber_properties h p).1,
    (chamber_properties h p).2.isPreconnected.image Prod.snd continuous_snd.continuousOn⟩

theorem piece_properties (h : Upper) (p : Pt) (b : ℝ) :
    IsOpen (piece h p b) ∧ Convex ℝ (piece h p b) :=
  ⟨(chamber_properties h p).1.inter ((vacancy_properties h b).1.preimage continuous_snd),
    (chamber_properties h p).2.inter
      ((vacancy_properties h b).2.linear_preimage (LinearMap.snd ℝ ℝ ℝ))⟩

theorem piece_overlap (h : Upper) (p : Pt) (b : ℝ) :
    (piece h p b).Nonempty ↔ (overlap h p b).Nonempty :=
  projected_overlap _ _

theorem component_at_member {h : Upper} {p z : Pt} {b : ℝ} (inside : z ∈ piece h p b) :
    z ∉ jointSlice h ∧ connectedComponentIn (jointSlice h)ᶜ z = piece h p b := by
  have hm : z ∈ (jointSlice h)ᶜ := by
    rw [joint_complement]
    exact ⟨connectedComponentIn_subset _ _ inside.1, connectedComponentIn_subset (horizSlice h)ᶜ b inside.2⟩
  refine ⟨hm,?_⟩
  rw [normalized_degree56_missing_component h z hm]
  unfold piece chamber vacancy
  rw [connectedComponentIn_eq inside.1,
      connectedComponentIn_eq (show z.2 ∈ connectedComponentIn (horizSlice h)ᶜ b from inside.2)]

/-- Both inclusions in the classification, including arbitrary component
representatives on either side of a projected intersection. -/
theorem components_iff (h : Upper) (C : Set Pt) :
    (∃ z ∈ (jointSlice h)ᶜ, C = connectedComponentIn (jointSlice h)ᶜ z) ↔
    ∃ p ∈ (tiltSlice h)ᶜ, ∃ b ∈ (horizSlice h)ᶜ, (overlap h p b).Nonempty ∧
      C = piece h p b := by
  constructor
  · rintro ⟨z,hz,rfl⟩
    have hp := hz
    rw [joint_complement] at hp
    exact ⟨z,hp.1,z.2,hp.2,⟨z.2,⟨z,mem_connectedComponentIn hp.1,rfl⟩,
      mem_connectedComponentIn hp.2⟩,normalized_degree56_missing_component h z hz⟩
  · rintro ⟨p,_,b,_,meet,rfl⟩
    obtain ⟨z,hz⟩ := (piece_overlap h p b).mpr meet
    exact ⟨z,(component_at_member hz).1,(component_at_member hz).2.symm⟩

theorem actual_joint_miss_iff :
    jointBoundary56 ≠ univ ↔ ∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty := by
  constructor
  · intro miss
    obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr miss
    obtain ⟨h,p,rfl⟩ := atPlane_cover z
    obtain ⟨q,_,b,_,ov,_⟩ := (components_iff h _).mp
      ⟨p,show p ∈ (jointSlice h)ᶜ from hz,rfl⟩
    exact ⟨h,q,b,ov⟩
  · rintro ⟨h,p,b,ov⟩
    obtain ⟨z,hz⟩ := (piece_overlap h p b).mpr ov
    exact Set.nonempty_compl.mp ⟨atPlane h z,(component_at_member hz).1⟩

theorem no_overlap_iff_one_component {h : Upper} {p : Pt} (hp : p ∉ tiltSlice h) :
    (∀ b, ¬ (overlap h p b).Nonempty) ↔
    ∃ u ∈ horizSlice h, closure (projection h p) ⊆ connectedComponentIn (horizSlice h) u := by
  constructor
  · intro none
    have cover : projection h p ⊆ horizSlice h := by
      intro u hu
      by_contra missed
      exact none u ⟨u,hu,mem_connectedComponentIn (show u ∈ (horizSlice h)ᶜ from missed)⟩
    have start : p.2 ∈ projection h p :=
      ⟨p,mem_connectedComponentIn (show p ∈ (tiltSlice h)ᶜ from hp),rfl⟩
    exact ⟨p.2,cover start,(projection_properties h p).2.closure.subset_connectedComponentIn
      (subset_closure start) (closure_minimal cover (horizontal_closed h))⟩
  · rintro ⟨u,_,hu⟩ b ⟨z,hz,miss⟩
    exact (connectedComponentIn_subset (horizSlice h)ᶜ b miss)
      (connectedComponentIn_subset _ _ (hu (subset_closure hz)))

theorem open_interval {S : Set ℝ} (op : IsOpen S) (conn : IsPreconnected S)
    (ne : S.Nonempty) (lower : BddBelow S) (upper : BddAbove S) :
    S = Ioo (sInf S) (sSup S) ∧ sInf S < sSup S := by
  have sub : S ⊆ interior (Icc (sInf S) (sSup S)) :=
    op.subset_interior_iff.mpr (subset_Icc_csInf_csSup lower upper)
  rw [interior_Icc] at sub
  have c : IsConnected S := ⟨ne,conn⟩
  exact ⟨sub.antisymm (c.Ioo_csInf_csSup_subset lower upper),nonempty_Ioo.mp (ne.mono sub)⟩

#print axioms components_iff
#print axioms actual_joint_miss_iff
#print axioms no_overlap_iff_one_component
#print axioms open_interval
end
end Ch6Upper.Plane56.Intervals

/-! Euclidean inradii within a single reduced plane. The distance comes from
the fixed-high-block embedding, including both varying coefficients. -/
namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def disk (c : Pt) (r : ℝ) : Set Pt := {z | planeSq c z < r^2}
def radii (S : Set Pt) : Set ℝ := {r | 0 < r ∧ ∃ c, disk c r ⊆ S}
def inradius (S : Set Pt) := sSup (radii S)

theorem disk_iff_physical (h : Upper) (c z : Pt) {r : ℝ} (hr : 0 < r) :
    z ∈ disk c r ↔ dist (atPlane h c) (atPlane h z) < r := by
  rw [← sq_lt_sq₀ dist_nonneg hr.le,atPlane_sq]
  simp [upperSq,disk]

theorem has_disk {S : Set Pt} (op : IsOpen S) (ne : S.Nonempty) :
    (radii S).Nonempty := by
  obtain ⟨c,hc⟩ := ne
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op c hc
  refine ⟨r,hr,c,?_⟩
  intro z hz
  apply sub
  rw [Metric.mem_ball,dist_comm,Prod.dist_eq,max_lt_iff,Real.dist_eq,Real.dist_eq]
  change (c.1-z.1)^2 + (c.2-z.2)^2 < r^2 at hz
  constructor
  · rw [← sq_lt_sq₀ (abs_nonneg _) hr.le,sq_abs]
    linarith [sq_nonneg (c.2-z.2)]
  · rw [← sq_lt_sq₀ (abs_nonneg _) hr.le,sq_abs]
    linarith [sq_nonneg (c.1-z.1)]

theorem diameter_bound {S : Set Pt} {l u r : ℝ}
    (bounds : ∀ z ∈ S, z.2 ∈ Ioo l u) (fits : r ∈ radii S) :
    r ≤ (u-l)/2 := by
  obtain ⟨hr,c,hc⟩ := fits
  have inside : c ∈ disk c r := by
    simp [disk,planeSq]
    positivity
  have mid := bounds c (hc inside)
  have lt := mid.1.trans mid.2
  by_contra! fail
  let t := (r+(u-l)/2)/2
  have lo : 0 < t := by unfold t; linarith
  have hi : t < r := by unfold t; linarith
  have sq := (sq_lt_sq₀ lo.le hr.le).2 hi
  have left : (c.1,c.2-t) ∈ disk c r := by
    change (c.1-c.1)^2 + (c.2-(c.2-t))^2 < r^2
    linarith
  have right : (c.1,c.2+t) ∈ disk c r := by
    change (c.1-c.1)^2 + (c.2-(c.2+t))^2 < r^2
    linarith
  have a : l < c.2-t := (bounds _ (hc left)).1
  have b : c.2+t < u := (bounds _ (hc right)).2
  unfold t at a b
  linarith

theorem radius_positive {S : Set Pt} {l u : ℝ} (op : IsOpen S) (ne : S.Nonempty)
    (bounds : ∀ z ∈ S, z.2 ∈ Ioo l u) : 0 < inradius S := by
  obtain ⟨r,hr⟩ := has_disk op ne
  exact hr.1.trans_le (le_csSup ⟨(u-l)/2,fun _ h => diameter_bound bounds h⟩ hr)

theorem radius_le {S : Set Pt} {l u : ℝ} (op : IsOpen S) (ne : S.Nonempty)
    (bounds : ∀ z ∈ S, z.2 ∈ Ioo l u) : inradius S ≤ (u-l)/2 :=
  csSup_le (has_disk op ne) fun _ h => diameter_bound bounds h

theorem radius_mono {S T : Set Pt} {l u : ℝ} (op : IsOpen T) (ne : T.Nonempty)
    (sub : T ⊆ S) (bounds : ∀ z ∈ S, z.2 ∈ Ioo l u) : inradius T ≤ inradius S := by
  apply csSup_le (has_disk op ne)
  rintro r ⟨hr,c,hc⟩
  exact le_csSup (s := radii S) ⟨(u-l)/2,fun _ h => diameter_bound bounds h⟩
    ⟨hr,c,hc.trans sub⟩

theorem radius_image {S T : Set Pt} {t : ℝ} (ht : 0 < t) (a : Pt)
    (sub : ∀ z ∈ S, t • z + (1-t) • a ∈ T)
    {r : ℝ} (fits : r ∈ radii S) : t*r ∈ radii T := by
  obtain ⟨hr,c,hc⟩ := fits
  refine ⟨mul_pos ht hr,t • c + (1-t) • a,?_⟩
  intro z hz
  let x : Pt := ((z.1-(1-t)*a.1)/t,(z.2-(1-t)*a.2)/t)
  have eq : t • x + (1-t) • a = z := by
    ext <;> simp only [x,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    all_goals field_simp; ring
  rw [← eq] at hz ⊢
  apply sub x
  apply hc
  have identity :
      planeSq (t • c + (1-t) • a) (t • x + (1-t) • a) = t^2*planeSq c x := by
    simp only [planeSq,Prod.fst_add,Prod.snd_add,Prod.smul_fst,Prod.smul_snd,smul_eq_mul]
    ring
  change planeSq (t • c + (1-t) • a) (t • x + (1-t) • a) < (t*r)^2 at hz
  rw [identity,mul_pow] at hz
  exact (mul_lt_mul_iff_right₀ (sq_pos_of_pos ht)).mp hz

#print axioms disk_iff_physical
#print axioms radius_positive
#print axioms radius_image
end
end Ch6Upper.Plane56.Intervals

/-! A strip cuts down the inradius by at most the fraction of the projected
interval which the strip retains. A fixed height on the boundary is allowed. -/
namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

private theorem fixed_height {S : Set Pt} {l r u v t : ℝ}
    (compact : IsCompact (closure S)) (proj : Prod.snd '' S = Ioo l r)
    (lr : l < r) (lu : l ≤ u) (vr : v ≤ r) (scale : t*(r-l) = v-u)
    (ht : 0 < t) (le : t ≤ 1) :
    ∃ a ∈ closure S, t*l + (1-t)*a.2 = u ∧ t*r + (1-t)*a.2 = v := by
  have closed : Icc l r ⊆ Prod.snd '' closure S := by
    rw [← closure_Ioo lr.ne,← proj]
    exact closure_minimal (image_mono subset_closure) (compact.image continuous_snd).isClosed
  rcases le.eq_or_lt with e|e
  · obtain ⟨a,ha,_⟩ := closed (left_mem_Icc.mpr lr.le)
    subst t
    exact ⟨a,ha,by linarith,by linarith⟩
  · let w := (u-t*l)/(1-t)
    have denom : 0 < 1-t := sub_pos.mpr e
    have hw : w ∈ Icc l r := by
      unfold w
      rw [mem_Icc,le_div_iff₀ denom,div_le_iff₀ denom]
      constructor <;> linarith
    obtain ⟨a,ha,eq⟩ := closed hw
    have eq' : (1-t)*a.2 = u-t*l := by
      rw [eq,show w = (u-t*l)/(1-t) from rfl,mul_div_cancel₀ _ denom.ne']
    exact ⟨a,ha,by linarith,by linarith⟩

theorem fit_strip {S : Set Pt} {l r u v : ℝ}
    (op : IsOpen S) (co : Convex ℝ S) (compact : IsCompact (closure S))
    (proj : Prod.snd '' S = Ioo l r) (lr : l < r)
    (lu : l ≤ u) (vr : v ≤ r) (uv : u < v) :
    ∃ a ∈ closure S, ∀ z ∈ S,
      ((v-u)/(r-l)) • z + (1-(v-u)/(r-l)) • a ∈ S ∩ Prod.snd ⁻¹' Ioo u v := by
  let t := (v-u)/(r-l)
  have tr : 0 < r-l := sub_pos.mpr lr
  have ht : 0 < t := div_pos (sub_pos.mpr uv) tr
  have le : t ≤ 1 := (div_le_one tr).mpr (by linarith)
  have scale : t*(r-l) = v-u := div_mul_cancel₀ _ tr.ne'
  obtain ⟨a,ha,lo,hi⟩ := fixed_height compact proj lr lu vr scale ht le
  refine ⟨a,ha,fun z hz => ⟨?_,?_⟩⟩
  · have here : z ∈ interior S := by rw [op.interior_eq];exact hz
    exact interior_subset (co.combo_interior_closure_mem_interior here ha ht
      (sub_nonneg.mpr le) (by ring))
  · have span : z.2 ∈ Ioo l r := proj ▸ (show z.2 ∈ Prod.snd '' S from ⟨z,hz,rfl⟩)
    change u < t*z.2+(1-t)*a.2 ∧ t*z.2+(1-t)*a.2 < v
    rw [← lo,← hi]
    exact ⟨add_lt_add_left (mul_lt_mul_of_pos_left span.1 ht) _,
      add_lt_add_left (mul_lt_mul_of_pos_left span.2 ht) _⟩

theorem radius_inequalities {S T : Set Pt} {l r u v : ℝ}
    (op : IsOpen S) (co : Convex ℝ S) (compact : IsCompact (closure S))
    (proj : Prod.snd '' S = Ioo l r)
    (strip : T = S ∩ Prod.snd ⁻¹' Ioo u v) (projT : Prod.snd '' T = Ioo u v)
    (ne : T.Nonempty) :
    0 < inradius S ∧ 0 < inradius T ∧
    inradius S / (r-l) * (v-u) ≤ inradius T ∧
    inradius T ≤ min (inradius S) ((v-u)/2) := by
  have sub : T ⊆ S := by rw [strip];exact inter_subset_left
  have opT : IsOpen T := by rw [strip];exact op.inter (isOpen_Ioo.preimage continuous_snd)
  have neS := ne.mono sub
  have boundS : ∀ z ∈ S, z.2 ∈ Ioo l r := by
    rw [← proj]; exact fun z hz => ⟨z,hz,rfl⟩
  have boundT : ∀ z ∈ T, z.2 ∈ Ioo u v := by
    rw [← projT]; exact fun z hz => ⟨z,hz,rfl⟩
  have lr : l < r := nonempty_Ioo.mp (by rw [← proj];exact neS.image _)
  have uv : u < v := nonempty_Ioo.mp (by rw [← projT];exact ne.image _)
  obtain ⟨lu,vr⟩ := (Ioo_subset_Ioo_iff uv).mp (show Ioo u v ⊆ Ioo l r by
    rw [← projT,← proj]; exact image_mono sub)
  refine ⟨radius_positive op neS boundS,radius_positive opT ne boundT,?_,
    le_min (radius_mono opT ne sub boundS) (radius_le opT ne boundT)⟩
  obtain ⟨a,_,fit⟩ := fit_strip op co compact proj lr lu vr uv
  rw [← strip] at fit
  let t := (v-u)/(r-l)
  have ht : 0 < t := div_pos (sub_pos.mpr uv) (sub_pos.mpr lr)
  rw [show inradius S / (r-l) * (v-u) = inradius S * t by unfold t;ring,
      ← le_div_iff₀ ht]
  apply csSup_le (has_disk op neS)
  intro x hx
  rw [le_div_iff₀ ht,mul_comm]
  exact le_csSup (s:=radii T) ⟨(v-u)/2,fun _ h => diameter_bound boundT h⟩
    (radius_image ht a fit hx)

theorem actual_strip {h : Upper} {p : Pt} {b : ℝ} :
    piece h p b = chamber h p ∩ Prod.snd ⁻¹' overlap h p b := by
  ext z
  exact ⟨fun hz => ⟨hz.1,⟨z,hz.1,rfl⟩,hz.2⟩,fun hz => ⟨hz.1,hz.2.2⟩⟩

theorem piece_projection (h : Upper) (p : Pt) (b : ℝ) :
    Prod.snd '' piece h p b = overlap h p b := by
  ext u
  constructor
  · rintro ⟨z,hz,rfl⟩
    exact ⟨⟨z,hz.1,rfl⟩,hz.2⟩
  · rintro ⟨⟨z,hz,rfl⟩,hu⟩
    exact ⟨z,⟨hz,hu⟩,rfl⟩

theorem actual_inradius {h : Upper} {p : Pt} {b l r u v : ℝ}
    (compact : IsCompact (closure (chamber h p))) (proj : projection h p = Ioo l r)
    (ov : overlap h p b = Ioo u v) (ne : (overlap h p b).Nonempty) :
    0 < inradius (chamber h p) ∧ 0 < inradius (piece h p b) ∧
    inradius (chamber h p) / (r-l) * (v-u) ≤ inradius (piece h p b) ∧
    inradius (piece h p b) ≤ min (inradius (chamber h p)) ((v-u)/2) := by
  exact radius_inequalities (chamber_properties h p).1 (chamber_properties h p).2 compact
    proj (by rw [actual_strip,ov]) ((piece_projection h p b).trans ov)
    ((piece_overlap h p b).mpr ne)

#print axioms fit_strip
#print axioms radius_inequalities
#print axioms actual_inradius
end
end Ch6Upper.Plane56.Intervals

/-! The first open gap after the component extending to the left.
The endpoints are attained by vertices in the physical incidence graph,
with the actual distance equal to the requested tolerance at both. -/
namespace Ch6Upper.Plane56.Intervals
open Set Metric MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 20000

def reverseNormal (s : NormalLine) : NormalLine :=
  ⟨-s.a,-s.b,-s.c,by simpa only [neg_sq] using s.unit⟩

theorem reverse_test (s : NormalLine) (a b r : ℝ) :
    intervalTest (reverseNormal s) a b r ↔ intervalTest s a b r := by
  have e : errLine (reverseNormal s) (a,b) = -errLine s (a,b) := by
    unfold errLine reverseNormal
    dsimp only
    ring
  rw [interval_iff,interval_iff,e,abs_neg]

theorem reverse_intervals (h k : Upper) (s : NormalLine) (hs : s.a ≠ 0) (b η : ℝ) :
    testedInterval h b η (enc k (reverseNormal s)) = testedInterval h b η (enc k s) := by
  ext a
  rw [← test_iff_interval h k b η a _ (show (reverseNormal s).a ≠ 0 from neg_ne_zero.mpr hs),
    ← test_iff_interval h k b η a _ hs,reverse_test]

theorem first_gap {ι : Type} [Finite ι] (I : ι → Set ℝ)
    (hc : ∀ i, IsClosed (I i)) (hv : ∀ i, (I i).OrdConnected)
    {R : ℝ} (tails : ∀ a : ℝ, R < |a| → a ∈ ⋃ i, I i) (fail : ¬ tailPath I) :
    ∃ l r : ℝ, l < r ∧ Iic l ⊆ ⋃ i, I i ∧
      (∃ i, l ∈ I i) ∧ (∃ i, r ∈ I i) ∧ ∀ a ∈ Ioo l r, a ∉ ⋃ i, I i := by
  let C := ⋃ i, I i
  let L := {x : ℝ | Iic x ⊆ C}
  have nonempty : L.Nonempty := by
    refine ⟨-R-1,?_⟩
    intro x hx
    have : x ≤ -R-1 := hx
    exact tails x (by linarith [neg_le_abs x])
  have miss : C ≠ univ := mt (finite_interval_chain I hc hv).mp fail
  obtain ⟨y,hy⟩ := (ne_univ_iff_exists_notMem _).mp miss
  have upper : BddAbove L := by
    refine ⟨y,fun x hx => le_of_not_gt fun lt => hy (hx ?_)⟩
    exact lt.le
  let l := sSup L
  have left : Iic l ⊆ C := by
    rw [← closure_Iio]
    apply closure_minimal _ (isClosed_iUnion_of_finite hc)
    intro x hx
    obtain ⟨z,hz,hxz⟩ := exists_lt_of_lt_csSup nonempty (show x < sSup L from hx)
    exact hz hxz.le
  let J := {i | I i ⊆ Ioi l}
  let D := ⋃ i ∈ J, I i
  have above : ∀ x, l < x → x ∈ C → x ∈ D := by
    intro x hx hxC
    obtain ⟨i,hi⟩ := mem_iUnion.mp hxC
    refine mem_iUnion₂_of_mem (show i ∈ J from ?_) hi
    intro z hz
    by_contra hm
    have hzl : z ≤ l := le_of_not_gt hm
    have hL : x ∈ L := by
      intro a ha
      rcases le_total a l with h|h
      · exact left h
      exact mem_iUnion_of_mem i ((hv i).out hz hi ⟨hzl.trans h,ha⟩)
    exact hx.not_ge (le_csSup upper hL)
  have dn : D.Nonempty := by
    let x := max l R + 1
    have hx : l < x := (le_max_left ..).trans_lt (lt_add_one _)
    have hr : R < x := (le_max_right ..).trans_lt (lt_add_one _)
    exact ⟨x,above x hx (tails x (hr.trans_le (le_abs_self x)))⟩
  have sub : D ⊆ Ioi l := by
    intro x hx
    obtain ⟨i,hi,hx⟩ := mem_iUnion₂.mp hx
    exact hi hx
  have lower : BddBelow D := ⟨l,fun _ h => (sub h).le⟩
  have closed : IsClosed D := (Set.toFinite J).isClosed_biUnion (fun i _ => hc i)
  have endmem := closed.csInf_mem dn lower
  obtain ⟨j,_,hj⟩ := mem_iUnion₂.mp endmem
  exact ⟨l,sInf D,sub endmem,left,mem_iUnion.mp (left self_mem_Iic),⟨j,hj⟩,
    fun x hx hxC => hx.2.not_ge (csInf_le lower (above x hx.1 hxC))⟩

def lineDistance (h : Upper) (b a : ℝ) := infDist (atPlane h (a,b)) (closure rawTilted)

theorem first_physical_gap {h : Upper} {b η : ℝ} (hη : 0 ≤ η)
    (ext : ∃ R : ℝ, ∀ a : ℝ, R < |a| → atPlane h (a,b) ∈ closure rawTilted)
    (miss : η < eL56 (baseAt h b)) :
    ∃ l r : ℝ, l < r ∧ (∀ a ≤ l, lineDistance h b a ≤ η) ∧
      (∃ i, l ∈ vertexInterval h b η i) ∧ (∃ i, r ∈ vertexInterval h b η i) ∧
      lineDistance h b l = η ∧ lineDistance h b r = η ∧
      ∀ a ∈ Ioo l r, η < lineDistance h b a := by
  have fails := not_le.mpr miss
  rw [source_threshold_graph h b η hη,not_or] at fails
  let I := vertexInterval h b η
  have iff' (a : ℝ) : lineDistance h b a ≤ η ↔ a ∈ ⋃ i, I i := by
    rw [lineDistance,component_intervals_iff h a b η hη,or_iff_right fails.1]
  obtain ⟨R,ht⟩ := ext
  have tails (a : ℝ) (ha : R < |a|) : a ∈ ⋃ i, I i := by
    apply (iff' a).mp
    rw [lineDistance,infDist_zero_of_mem (ht a ha)]
    exact hη
  have hi (c : ConnectedComponents (Eligible h η)) : IsClosed (I c) ∧ (I c).OrdConnected :=
    source_interval_components h b η hη fails.1 (Quotient.out c)
  obtain ⟨_,hu⟩ := source_uniform_finite
  let _ := (hu h η).1
  obtain ⟨l,r,lt,left,hl,hr,openGap⟩ :=
    first_gap I (fun i => (hi i).1) (fun i => (hi i).2) tails fails.2
  have gap (a : ℝ) (ha : a ∈ Ioo l r) : η < lineDistance h b a :=
    lt_of_not_ge fun le => openGap a ha ((iff' a).mp le)
  have cont : Continuous (lineDistance h b) :=
    (lipschitz_infDist_pt (closure rawTilted)).continuous.comp
      (continuous_atPlane_joint.comp (continuous_const.prodMk (continuous_id.prodMk continuous_const)))
  have bound : Icc l r ⊆ {a | η ≤ lineDistance h b a} := by
    rw [← closure_Ioo lt.ne]
    exact closure_minimal (fun a ha => (gap a ha).le) (isClosed_le continuous_const cont)
  exact ⟨l,r,lt,fun a ha => (iff' a).mpr (left ha),hl,hr,
    le_antisymm ((iff' l).mpr (mem_iUnion.mpr hl)) (bound (left_mem_Icc.mpr lt.le)),
    le_antisymm ((iff' r).mpr (mem_iUnion.mpr hr)) (bound (right_mem_Icc.mpr lt.le)),gap⟩

#print axioms reverse_test
#print axioms reverse_intervals
#print axioms first_gap
#print axioms first_physical_gap
end
end Ch6Upper.Plane56.Intervals

/-! Uniform finiteness applies to both kinds of complementary fibers,
their joint intersection and the tolerance line vertices. -/
namespace Ch6Upper.Plane56.Intervals
open Set MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented MF25.ChapterSix.FiberCount
open StructureCompetition.RealProjection StructureCompetition.SemiGeometry
noncomputable section
set_option maxHeartbeats 3000000
set_option maxRecDepth 18000

def sectionBase : (Upper × ℝ) →ₗ[ℝ] Base where
  toFun z := baseAt z.1 z.2
  map_add' := by
    intro x y
    apply PiLp.ext; intro i
    change (if hi : i.val < 50 then x.1 ⟨i.val,hi⟩ + y.1 ⟨i.val,hi⟩ else x.2+y.2) =
      (if hi : i.val < 50 then x.1 ⟨i.val,hi⟩ else x.2) +
      (if hi : i.val < 50 then y.1 ⟨i.val,hi⟩ else y.2)
    split <;> rfl
  map_smul' := by
    intro t x
    change baseAt (t • x.1) (t*x.2) = t • baseAt x.1 x.2
    apply PiLp.ext; intro i
    change (if hi : i.val < 50 then t*x.1 ⟨i.val,hi⟩ else t*x.2) =
      t*(if hi : i.val < 50 then x.1 ⟨i.val,hi⟩ else x.2)
    split <;> rfl

theorem horizontal_slice_semi : Semi (fun z : Upper × ℝ => z.2 ∈ horizSlice z.1) :=
  (semi_closure QuarticData.horizontal_semi).preimage (PMap.linear sectionBase)

theorem joint_missing_semi : Semi (fun z : Upper × Pt => z.2 ∉ jointSlice z.1) := by
  have get : PMap (fun z : Upper × Pt => (z.1,z.2.2)) :=
    PMap.fst.prod (PMap.snd.comp PMap.snd)
  apply (source_slice_semi.neg.and (horizontal_slice_semi.neg.preimage get)).congr
  intro z
  change _ ↔ z.2 ∈ (jointSlice z.1)ᶜ
  rw [joint_complement]
  rfl

abbrev ComponentCount {E : Type} [TopologicalSpace E] (S : Set E) (n : ℕ) : Prop :=
  Finite (ConnectedComponents S) ∧ Nat.card (ConnectedComponents S) ≤ n

theorem uniform_horizontal_components :
    ∃ n : ℕ, ∀ h : Upper, ComponentCount (horizSlice h)ᶜ n :=
  uniform_fiber_component_bound {z : Upper × ℝ | z.2 ∉ horizSlice z.1} horizontal_slice_semi.neg

theorem uniform_joint_components :
    ∃ n : ℕ, ∀ h : Upper, ComponentCount (jointSlice h)ᶜ n :=
  uniform_fiber_component_bound {z : Upper × Pt | z.2 ∉ jointSlice z.1} joint_missing_semi

private lemma enlarge {E : Type} [TopologicalSpace E] {S : Set E} {n m : ℕ}
    (small : ComponentCount S n) (le : n ≤ m) : ComponentCount S m :=
  ⟨small.1,small.2.trans le⟩

theorem uniform_four_bounds :
    ∃ n : ℕ, ∀ (h : Upper) (η : ℝ),
      ComponentCount (tiltSlice h)ᶜ n ∧ ComponentCount (horizSlice h)ᶜ n ∧
      ComponentCount (jointSlice h)ᶜ n ∧ ComponentCount (Eligible h η) n := by
  obtain ⟨a,ha⟩ := uniform_physical_plane_chambers
  obtain ⟨b,hb⟩ := uniform_horizontal_components
  obtain ⟨c,hc⟩ := uniform_joint_components
  obtain ⟨d,hd⟩ := source_uniform_finite
  exact ⟨a+b+c+d,fun h η => ⟨enlarge (ha h) (by omega),enlarge (hb h) (by omega),
    enlarge (hc h) (by omega),enlarge (hd h η) (by omega)⟩⟩

#print axioms horizontal_slice_semi
#print axioms joint_missing_semi
#print axioms uniform_four_bounds
end
end Ch6Upper.Plane56.Intervals

/-! A common gap persists when the high block varies. Its existence can
equivalently be tested at rational high coefficients and a rational cubic
coordinate with a strictly positive rational tolerance. This existential
criterion makes no assertion that a witness exists. -/
namespace Ch6Upper.Plane56.Intervals
open Set Metric MF25.ChapterSix.Quartic MF25.ChapterSix.HistoryJets
open MF25.ChapterSix.HistoryJets.Oriented
noncomputable section
set_option maxHeartbeats 2500000
set_option maxRecDepth 20000

theorem moving_neighborhood {h : Upper} {p : Pt} {b : ℝ}
    (ne : (overlap h p b).Nonempty) :
    ∃ z ∈ piece h p b, ∃ r : ℝ, 0 < r ∧ ∀ (k : Upper) (q : Pt),
      upperSq h k + planeSq z q < r^2 → q ∉ jointSlice k := by
  obtain ⟨z,hz⟩ := (piece_overlap h p b).mpr ne
  have op : IsOpen (jointBoundary56)ᶜ := isClosed_closure.isOpen_compl
  obtain ⟨r,hr,sub⟩ := Metric.isOpen_iff.mp op (atPlane h z) (component_at_member hz).1
  refine ⟨z,hz,r,hr,?_⟩
  intro k q small
  change atPlane k q ∈ jointBoundary56ᶜ
  apply sub
  rw [mem_ball,dist_comm,← sq_lt_sq₀ dist_nonneg hr.le,atPlane_sq]
  exact small

def ratHigh (v : Fin 50 → ℚ) : Upper := fun i => (v i : ℝ)
def ratPlane (v : ℚ × ℚ) : Pt := ((v.1 : ℝ),(v.2 : ℝ))

theorem rational_plane :
    jointBoundary56 ≠ univ ↔ ∃ (v : Fin 50 → ℚ) (w : ℚ × ℚ), ratPlane w ∉ jointSlice (ratHigh v) := by
  constructor
  · intro miss
    have high : DenseRange ratHigh := DenseRange.piMap (ι:=Fin 50)
      (X:=fun _ => ℚ) (Y:=fun _ => ℝ) (f:=fun _ (x : ℚ) => (x : ℝ))
      (fun _ => Rat.denseRange_cast)
    have rat : DenseRange (fun x : ℚ => (x : ℝ)) := Rat.denseRange_cast
    have low : DenseRange ratPlane := rat.prodMap rat
    let M := {v : Upper × Pt | atPlane v.1 v.2 ∉ jointBoundary56}
    have op : IsOpen M := (show IsClosed jointBoundary56 from isClosed_closure).isOpen_compl.preimage
      continuous_atPlane_joint
    obtain ⟨z,hz⟩ := Set.nonempty_compl.mpr miss
    obtain ⟨h,p,rfl⟩ := atPlane_cover z
    obtain ⟨⟨v,w⟩,outside⟩ := (high.prodMap low).exists_mem_open op ⟨(h,p),hz⟩
    exact ⟨v,w,outside⟩
  · rintro ⟨v,w,miss⟩
    exact Set.nonempty_compl.mp ⟨atPlane (ratHigh v) (ratPlane w),miss⟩

theorem positive_at_point {h : Upper} {a b : ℝ} :
    (a,b) ∉ jointSlice h ↔ 0 < eH56 (baseAt h b) ∧ 0 < lineDistance h b a := by
  have ht : (closure rawTilted).Nonempty := ⟨_,subset_closure (tilted_anchor 0)⟩
  have hh : (closure horizontalBases).Nonempty := ⟨_,subset_closure horizontal_anchor⟩
  change (a,b) ∈ (jointSlice h)ᶜ ↔ _
  rw [joint_complement,eH56,lineDistance,← isClosed_closure.notMem_iff_infDist_pos hh,
    ← isClosed_closure.notMem_iff_infDist_pos ht]
  exact ⟨fun e => ⟨e.2,e.1⟩,fun e => ⟨e.2,e.1⟩⟩

def graphFailure (h : Upper) (b η : ℝ) :=
  η < eH56 (baseAt h b) ∧ ¬sourceHorizontal h b η ∧ ¬tailPath (vertexInterval h b η)

theorem graphFailure_iff {h : Upper} {b η : ℝ} (he : 0 ≤ η) :
    graphFailure h b η ↔ ∃ a : ℝ, η < eH56 (baseAt h b) ∧ η < lineDistance h b a := by
  rw [graphFailure,← not_or,← source_threshold_graph h b η he,not_le]
  constructor
  · rintro ⟨hh,ht⟩
    by_contra fail
    apply ht.not_ge
    apply ciSup_le
    exact fun a => le_of_not_gt fun g => fail ⟨a,hh,g⟩
  · rintro ⟨a,hh,ht⟩
    exact ⟨hh,ht.trans_le (le_ciSup (eL56_bounded _) a)⟩

theorem rational_graph_iff :
    (∃ (h : Upper) (p : Pt) (b : ℝ), (overlap h p b).Nonempty) ↔
    ∃ (v : Fin 50 → ℚ) (b t : ℚ), (0:ℝ) < (t:ℝ) ∧ graphFailure (ratHigh v) b t := by
  rw [← actual_joint_miss_iff]
  constructor
  · intro miss
    obtain ⟨v,⟨a,b⟩,gap⟩ := rational_plane.mp miss
    obtain ⟨hh,ht⟩ := (positive_at_point (h:=ratHigh v) (a:=(a:ℝ)) (b:=(b:ℝ))).mp gap
    obtain ⟨t,pos,small⟩ := exists_rat_btwn (lt_min hh ht)
    exact ⟨v,b,t,pos,(graphFailure_iff pos.le).mpr
      ⟨a,(lt_min_iff.mp small).1,(lt_min_iff.mp small).2⟩⟩
  · rintro ⟨v,b,t,pos,gap⟩
    obtain ⟨a,hh,ht⟩ := (graphFailure_iff pos.le).mp gap
    have miss := (positive_at_point (h:=ratHigh v) (a:=a) (b:=b)).mpr ⟨pos.trans hh,pos.trans ht⟩
    exact Set.nonempty_compl.mp ⟨atPlane (ratHigh v) (a,b),miss⟩

#print axioms moving_neighborhood
#print axioms rational_plane
#print axioms positive_at_point
#print axioms graphFailure_iff
#print axioms rational_graph_iff
end
end Ch6Upper.Plane56.Intervals
