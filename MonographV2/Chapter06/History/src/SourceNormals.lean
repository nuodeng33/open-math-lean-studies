import ActualLimitingDirections
import ClosedSourceComponents
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
def highZ (z:Full) : Upper := fun i => z.fst i.castSucc
def xyZ (z:Full) : Pt := (z.snd, z.fst (Fin.last 50))
theorem restore_atPlane (z:Full) : atPlane (highZ z) (xyZ z)=z := by
  apply WithLp.ofLp_injective 2
  apply Prod.ext
  · apply PiLp.ext; intro i
    refine Fin.lastCases ?_ (fun j=>?_) i
    · change (if hi : (Fin.last 50).val<50 then highZ z ⟨_,hi⟩ else (xyZ z).2) = z.fst (Fin.last 50)
      simp only [Fin.val_last,lt_irrefl,↓reduceDIte];rfl
    · change (if hi : j.castSucc.val<50 then _ else _) = _
      simp only [Fin.val_castSucc,j.isLt,↓reduceDIte];rfl
  · rfl
theorem highZ_plane (h:Upper) (v:Pt) : highZ (atPlane h v)=h := by
  funext j
  change (if hi : j.val < 50 then _ else _) = _
  simp only [j.isLt,↓reduceDIte];rfl
theorem xyZ_plane (h:Upper) (v:Pt) : xyZ (atPlane h v)=v := by
  apply Prod.ext
  · rfl
  · change (if hi : (Fin.last 50).val<50 then h ⟨_,hi⟩ else v.2) = v.2
    simp only [Fin.val_last,lt_irrefl,↓reduceDIte]
def len (u:Pt) : ℝ := Real.sqrt (u.1^2+u.2^2)
theorem len_pos {u:Pt} (hu:‖u‖=1) : 0<len u := by
  apply Real.sqrt_pos_of_pos
  by_contra! hh
  have a : u.1=0 := by nlinarith [sq_nonneg u.2]
  have b : u.2=0 := by nlinarith [sq_nonneg u.1]
  have h0 : u=0 := Prod.ext a b
  simp [h0] at hu
def makeNormal (z:Full) (u:Pt) (hu:‖u‖=1) : NormalLine :=
  ⟨-u.2/len u,u.1/len u,(-u.2*(xyZ z).1+u.1*(xyZ z).2)/len u,by
    have he : (len u)^2=u.1^2+u.2^2 := Real.sq_sqrt (by positivity)
    field_simp [ne_of_gt (len_pos hu)];nlinarith only [he]⟩
def lineData (w:Full×Pt) : Data :=
  (highZ w.1,-w.2.2/len w.2,w.2.1/len w.2,(-w.2.2*(xyZ w.1).1+w.2.1*(xyZ w.1).2)/len w.2)
theorem make_onLine (z:Full) (u:Pt) (hu:‖u‖=1) : onLine (makeNormal z u hu) (xyZ z) := by
  unfold onLine makeNormal;dsimp only;ring
theorem data_cont {z : Full} {u : Pt} (hu:‖u‖=1) : ContinuousAt lineData (z,u) := by
  have n : len (z,u).2 ≠0 := (len_pos hu).ne'
  have hd : Continuous (fun t : Full × Pt => len t.2) := by unfold len; fun_prop
  unfold lineData
  apply ContinuousAt.prodMk
  · unfold highZ
    apply Continuous.continuousAt
    apply continuous_pi
    intro i
    fun_prop
  apply ContinuousAt.prodMk
  · exact (continuous_snd.comp continuous_snd).neg.continuousAt.div hd.continuousAt n
  apply ContinuousAt.prodMk
  · exact (continuous_fst.comp continuous_snd).continuousAt.div hd.continuousAt n
  · have hn : Continuous (fun t:Full × Pt => -t.2.2*(xyZ t.1).1+t.2.1*(xyZ t.1).2) := by unfold xyZ; fun_prop
    exact hn.continuousAt.div hd.continuousAt n
/-- The joint closure of data of the quartic readout lines in the eleven original charts. -/
def sourceNormals : Set Data := closure (lineData '' incidence)
theorem data_mem_of_incidence {z:Full} {u:Pt} (hu:‖u‖=1) (hs:(z,u)∈closure incidence) :
    lineData (z,u) ∈ sourceNormals := by
  obtain ⟨w,hw,ht⟩ := mem_closure_iff_seq_limit.mp hs
  exact mem_closure_of_tendsto ((data_cont hu).tendsto.comp ht)
    (Eventually.of_forall fun n => mem_image_of_mem lineData (hw n))
theorem source_normal_present {z:Full} {u:Pt} (hu:‖u‖=1) (hs:(z,u)∈closure incidence) :
    present (highZ z) (makeNormal z u hu) := by
  intro w hw
  let v := xyZ z
  have he : normal u w = normal u v := by
    change (-u.2/len u)*w.1+(u.1/len u)*w.2 = (-u.2*v.1+u.1*v.2)/len u at hw
    field_simp [(len_pos hu).ne'] at hw
    change u.1*w.2-u.2*w.1=u.1*v.2-u.2*v.1
    linarith only [hw]
  obtain ⟨t,ht⟩ := normal_fiber hu he
  rw [ht];change atPlane (highZ z) (v+t • u) ∈ closure rawTilted
  rw [plane_add,show atPlane (highZ z) v=z from restore_atPlane z]
  exact translate_of_joint_closure hs t
theorem sourceNormals_subset : sourceNormals ⊆ actualLines := by
  apply closure_minimal _ actualLines_closed
  rintro d ⟨⟨z,u⟩,hi,rfl⟩
  obtain ⟨_,v,_,_,hu⟩ := (show (z,u)∈incidence from hi)
  change unitDir v=u at hu
  have hn : ‖u‖=1 := hu ▸ unitDir_norm v
  exact (mem_actualLines _).mpr ⟨makeNormal z u hn,rfl,source_normal_present hn (subset_closure hi)⟩
theorem raw_closed_iff_source_normal (h:Upper) (w:Pt) :
    w∈tiltSlice h ↔ ∃ s:NormalLine, enc h s∈sourceNormals ∧ onLine s w := by
  constructor
  · intro hw
    obtain ⟨u,hn,hi⟩ := (closure_iff_joint_direction _).mp hw
    let z := atPlane h w
    let s := makeNormal z u hn
    refine ⟨s,?_,?_⟩
    · have he : enc (highZ z) s = lineData (z,u) := rfl
      rw [show h=highZ z from (highZ_plane h w).symm,he]
      exact data_mem_of_incidence hn hi
    · simpa only [xyZ_plane] using make_onLine (atPlane h w) u hn
  · rintro ⟨s,hs,hw⟩
    have ht := (mem_actualLines _).mp (sourceNormals_subset hs)
    obtain ⟨s',he,hp⟩ := ht
    have ha := congrArg (fun d:Data => d.2.1) he
    have hb := congrArg (fun d:Data => d.2.2.1) he
    have hc := congrArg (fun d:Data => d.2.2.2) he
    apply hp w
    change s'.a*w.1+s'.b*w.2 = s'.c
    change s'.a=s.a at ha
    change s'.b=s.b at hb
    change s'.c=s.c at hc
    rw [ha,hb,hc];exact hw
#print axioms raw_closed_iff_source_normal
end
end MF25.ChapterSix.HistoryJets.Oriented
