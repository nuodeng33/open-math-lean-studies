module
public import Hist56.JointLines

@[expose] public section

-- ActualLineTopology.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
abbrev Data := Upper × ℝ × ℝ × ℝ
def enc (h : Upper) (s : NormalLine) : Data := (h,s.a,s.b,s.c)
def rawfoot (t : Data) (v : Pt) : Pt :=
  let d := t.2.1*v.1+t.2.2.1*v.2-t.2.2.2
  (v.1-d*t.2.1,v.2-d*t.2.2.1)
theorem continuous_atPlane_joint : Continuous (fun v : Upper × Pt => atPlane v.1 v.2) := by
  have hb : Continuous (fun v : Upper × Pt => baseAt v.1 v.2.2) := by
    apply (PiLp.continuous_toLp 2 (fun _ : Fin 51 => ℝ)).comp
    apply continuous_pi
    intro i
    by_cases hi : i.val<50
    · simp only [hi, ↓reduceDIte]
      exact (continuous_apply (⟨i.val,hi⟩:Fin 50)).comp continuous_fst
    · simp only [hi, ↓reduceDIte]
      exact continuous_snd.comp continuous_snd
  exact (WithLp.prod_continuous_toLp 2 Base ℝ).comp (hb.prodMk (continuous_fst.comp continuous_snd))
def actualLines : Set Data := {t | t.2.1^2+t.2.2.1^2=1} ∩
    ⋂ w : Pt, {t | atPlane t.1 (rawfoot t w) ∈ closure rawTilted}
theorem actualLines_closed : IsClosed actualLines := by
  apply IsClosed.inter
  · apply isClosed_eq <;> fun_prop
  · apply isClosed_iInter
    intro w
    apply isClosed_closure.preimage
    exact continuous_atPlane_joint.comp (show Continuous (fun t : Data => (t.1, rawfoot t w)) by unfold rawfoot; fun_prop)
theorem mem_actualLines (t : Data) :
    t ∈ actualLines ↔ ∃ s : NormalLine, enc t.1 s=t ∧ present t.1 s := by
  rcases t with ⟨h,p,q,c⟩
  constructor
  · rintro ⟨hn,hf⟩
    let s : NormalLine := ⟨p,q,c,hn⟩
    refine ⟨s,rfl,?_⟩
    intro w hw
    have hz := mem_iInter.mp hf w
    change atPlane h (w.1-(p*w.1+q*w.2-c)*p,w.2-(p*w.1+q*w.2-c)*q) ∈ closure rawTilted at hz
    change p*w.1+q*w.2=c at hw
    simpa [hw,tiltSlice] using hz
  · rintro ⟨⟨p',q',c',hn⟩,eq,hp⟩
    cases eq
    refine ⟨hn, mem_iInter.mpr fun w => ?_⟩
    exact hp _ (foot_mem _ w)
def rawTest (h : Upper) (b η : ℝ) : Set (Data × ℝ) :=
  Prod.fst ⁻¹' actualLines ∩ {v | upperSq h v.1.1 +
    (v.1.2.1*v.2+v.1.2.2.1*b-v.1.2.2.2)^2 ≤ η^2}
theorem rawTest_closed (h : Upper) (b η : ℝ) :
    IsClosed (rawTest h b η) := by
  apply (actualLines_closed.preimage continuous_fst).inter
  apply isClosed_le _ continuous_const
  unfold upperSq
  fun_prop
/-- In particular a bounded-output subsequence whose line data converge does not
lose its program: a limit with zero first normal coefficient is a genuine
horizontal success, not a spurious open endpoint. -/
theorem limit_test {h : Upper} {b η : ℝ} 
    {pts : ℕ → Data × ℝ} {t : Data} {x : ℝ}
    (hx : Tendsto pts atTop (𝓝 (t,x))) (hm : ∀ n, pts n ∈ rawTest h b η) :
    ∃ s : NormalLine, enc t.1 s=t ∧ present t.1 s ∧ upperSq h t.1 ≤ η^2 ∧
      intervalTest s x b (Real.sqrt (η^2-upperSq h t.1)) := by
  have hz := (rawTest_closed h b η).mem_of_tendsto hx (Filter.Eventually.of_forall hm)
  obtain ⟨s,he,hp⟩ := (mem_actualLines t).mp hz.1
  have he' : s.a=t.2.1 := congrArg (fun v:Data => v.2.1) he
  have he'' : s.b=t.2.2.1 := congrArg (fun v:Data => v.2.2.1) he
  have he''' : s.c=t.2.2.2 := congrArg (fun v:Data => v.2.2.2) he
  have hh : upperSq h t.1 + (s.a*x+s.b*b-s.c)^2 ≤ η^2 := by
    rw [he',he'',he''']; exact hz.2
  have hu : upperSq h t.1 ≤ η^2 := by linarith only [hh,sq_nonneg (s.a*x+s.b*b-s.c)]
  refine ⟨s,he,hp,hu,(interval_iff ..).mpr ?_⟩
  apply (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hu)).mpr
  unfold errLine; dsimp; rw [sq_abs]; linarith only [hh]
def center (b : ℝ) (t : Data) : ℝ := (t.2.2.2-t.2.2.1*b)/t.2.1
def halfWidth (h : Upper) (η : ℝ) (t : Data) : ℝ :=
  Real.sqrt (η^2-upperSq h t.1)/|t.2.1|
def testedInterval (h : Upper) (b η : ℝ) (t : Data) : Set ℝ :=
  Icc (center b t-halfWidth h η t) (center b t+halfWidth h η t)
theorem test_iff_interval (h k : Upper) (b η x : ℝ) (s : NormalLine) (hs : s.a ≠ 0) :
    intervalTest s x b (Real.sqrt (η^2-upperSq h k)) ↔ x ∈ testedInterval h b η (enc k s) := by
  simp only [intervalTest,ite_eq_right hs]; rfl
/-- On every connected set of genuine nonhorizontal parameters this is an
interval, not a collection of gaps. Finite endpoint inclusion is a separate claim. -/
theorem interval_of_component {S : Set Data} (hS : IsPreconnected S)
    (hp : ∀ t∈S, t.2.1 ≠ 0) (h : Upper) (b η : ℝ) :
    (⋃ t∈S, testedInterval h b η t).OrdConnected := by
  let U := ⋃ t∈S, testedInterval h b η t
  have cw (t : Data) : 0 ≤ halfWidth h η t :=
    div_nonneg (Real.sqrt_nonneg _) (abs_nonneg _)
  have hc (t : Data) : center b t ∈ testedInterval h b η t :=
    ⟨sub_le_self _ (cw t),le_add_of_nonneg_right (cw t)⟩
  have hi (t : Data) (ht:t∈S) : testedInterval h b η t ⊆ U :=
    subset_iUnion_of_subset t (subset_iUnion_of_subset ht Subset.rfl)
  have K : IsPreconnected (center b '' S) := by
    apply hS.image
    unfold center
    exact (by fun_prop : Continuous fun t : Data => t.2.2.2-t.2.2.1*b).continuousOn.div
      (by fun_prop : Continuous fun t : Data => t.2.1).continuousOn hp
  have sub : center b '' S ⊆ U := by
    rintro x ⟨t,ht,rfl⟩; exact hi _ ht (hc _)
  apply isPreconnected_iff_ordConnected.mp
  apply isPreconnected_of_forall_pair
  intro x hx y hy
  obtain ⟨t,ht,hxt⟩ := mem_iUnion₂.mp hx
  obtain ⟨v,hv,hyv⟩ := mem_iUnion₂.mp hy
  refine ⟨(testedInterval h b η t ∪ center b '' S) ∪ testedInterval h b η v,
    union_subset (union_subset (hi _ ht) sub) (hi _ hv), Or.inl (Or.inl hxt),Or.inr hyv,?_⟩
  exact ((isPreconnected_Icc.union' ⟨center b t,hc t,mem_image_of_mem _ ht⟩ K).union'
    ⟨center b v, Or.inr (mem_image_of_mem _ hv),hc v⟩ isPreconnected_Icc)
#print axioms limit_test
#print axioms interval_of_component
end
end MF25.ChapterSix.HistoryJets.Oriented
end

-- ActualLimitingDirections.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric Polynomial MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
/-- Witnessing directions here are exactly the ones supplied by the realized
original program, not all arbitrary lines a closed union might contain. -/
def unitDir (v : Params) : Pt := ‖slopeDir v‖⁻¹ • slopeDir v
def incidence : Set (Full × Pt) :=
  {t | ∃ (l : TLabel) (v : Params), normalized (tiltedOutput l v) ∧
    project (tiltedOutput l v)=t.1 ∧ unitDir v=t.2}
theorem incidence_fiber {z : Full} (hz : z∈rawTilted) :
    ∃ u : Pt, (z,u) ∈ incidence := by
  obtain ⟨l,v,hn,eq⟩ := hz
  exact ⟨unitDir v,l,v,hn,eq,rfl⟩
theorem unitDir_norm (v : Params) : ‖unitDir v‖=1 := by
  have hn : slopeDir v ≠ 0 := by
    intro e
    have er := congrArg Prod.fst e
    exact one_ne_zero (show (1:ℝ)=0 from er)
  unfold unitDir
  rw [norm_smul_of_nonneg (inv_nonneg.mpr (norm_nonneg _)),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hn)]
theorem incidence_translate {t : Full × Pt} (ht : t∈incidence) (s : ℝ) :
    t.1 + rise (s • t.2) ∈ rawTilted := by
  obtain ⟨l,v,hn,hz,hd⟩ := ht
  rw [←hz,←hd]
  let k := s * ‖slopeDir v‖⁻¹
  refine ⟨l,shift v k,?_,?_⟩
  · obtain ⟨h1,h2⟩ := hn
    have high (j : Nat) (hj : 4<j) : (quart v).coeff j = 0 :=
      coeff_eq_zero_of_natDegree_lt ((quart_jet v).cap.trans_lt hj)
    rw [tilt_shift]
    simp only [normalized,coeff_add,coeff_C_mul,high 56 (by decide),high 55 (by decide),mul_zero,add_zero,h1,h2,and_self]
  · rw [tilt_shift,project_add_quart,unitDir,smul_smul]
def translate (s:ℝ) (t:Full × Pt) : Full := t.1 + rise (s • t.2)
private theorem translate_cont (s:ℝ) : Continuous (translate s) := by
  let g : Full × Pt → Pt := fun t => s • t.2
  have hg : Continuous g := continuous_const_smul s |>.comp (continuous_snd : Continuous (Prod.snd : Full × Pt → Pt))
  exact (continuous_fst : Continuous (Prod.fst : Full × Pt → Full)).add (rise_cont.comp hg)
private theorem translate_maps (s : ℝ) : Set.MapsTo (translate s) incidence rawTilted := by
  intro t ht
  exact incidence_translate (t:=t) ht s
/-- Closure before section, for actual program-given directions. -/
theorem translate_of_joint_closure {z : Full} {u : Pt}
    (hu : (z,u)∈closure incidence) (s : ℝ) : z+rise (s • u) ∈ closure rawTilted := by
  have HH : MapsTo (translate s) (closure incidence) (closure rawTilted) := (translate_maps s).closure (translate_cont s)
  exact @HH (z,u) hu
/-- Every point in the closed reduced image has *an actual* limiting direction.
The converse follows by translation zero; in neither direction are parameters
bounded, nor do we interchange restriction to a high block with closure. -/
theorem closure_iff_joint_direction (z : Full) :
    z ∈ closure rawTilted ↔ ∃ u : Pt, ‖u‖=1 ∧ (z,u)∈closure incidence := by
  constructor
  · intro hz
    obtain ⟨w,hw,hlim⟩ := mem_closure_iff_seq_limit.mp hz
    choose dir hin using fun n => incidence_fiber (hw n)
    have hs (n : ℕ) : dir n ∈ sphere 0 1 := by
      obtain ⟨_,v,_,_,he⟩ := hin n
      change dist (dir n) 0 = 1
      change unitDir v = dir n at he
      rw [dist_zero_right,←he];exact unitDir_norm v
    obtain ⟨u,hu,ψ,hψ,hdir⟩ := (isCompact_sphere (0 : Pt) 1).tendsto_subseq hs
    refine ⟨u,by simpa only [mem_sphere,dist_zero_right] using hu,?_⟩
    have hw' := hlim.comp hψ.tendsto_atTop
    exact mem_closure_of_tendsto (hw'.prodMk_nhds hdir) (Eventually.of_forall fun n => hin (ψ n))
  · rintro ⟨u,_,hu⟩
    have rz : rise (0 : Pt)=0 := by change WithLp.toLp 2 ((0:ℝ) • eB,(0:ℝ)) = 0; rw [zero_smul]; rfl
    simpa only [zero_smul,rz,add_zero] using translate_of_joint_closure hu 0
#print axioms closure_iff_joint_direction
#print axioms translate_of_joint_closure
end
end MF25.ChapterSix.HistoryJets.Oriented
end

-- ComponentEnds.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
/-- Coordinates of any tested line are simultaneously bounded when the tested
quartic output is bounded. In particular intercepts cannot escape to infinity. -/
theorem tested_norm_bound {h : Upper} {b η x R : ℝ} (hη : 0 ≤ η) (hx : |x|≤R)
    {t : Data} (ht : (t,x)∈rawTest h b η) :
    ‖t‖ ≤ ‖h‖ + η + R + |b| + 1 := by
  rcases t with ⟨k,p,q,c⟩
  have hn : p^2+q^2=1 := ht.1.1
  have he : upperSq h k+(p*x+q*b-c)^2≤η^2 := ht.2
  have hU : 0 ≤ upperSq h k := Finset.sum_nonneg fun i _ => sq_nonneg (h i - k i)
  have hp : |p|≤1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; nlinarith only [hn,sq_nonneg q])
  have hq : |q|≤1 := (sq_le_sq₀ (abs_nonneg _) (by norm_num)).mp (by rw [sq_abs]; nlinarith only [hn,sq_nonneg p])
  have herr : |p*x+q*b-c| ≤ η := (sq_le_sq₀ (abs_nonneg _) hη).mp (by rw [sq_abs]; linarith only [he,hU])
  have hR := (abs_nonneg x).trans hx
  have hk : ‖k‖ ≤ ‖h‖+η := by
    apply (pi_norm_le_iff_of_nonneg (by positivity)).mpr
    intro i
    have hi : (h i-k i)^2 ≤ upperSq h k :=
      Finset.single_le_sum (f := fun j => (h j-k j)^2) (fun _ _ => sq_nonneg _) (Finset.mem_univ i)
    have hd : |h i-k i| ≤ η := (sq_le_sq₀ (abs_nonneg _) hη).mp (by rw [sq_abs];linarith only [hi,he,sq_nonneg (p*x+q*b-c)])
    have hh : |h i|≤‖h‖ := norm_le_pi_norm h i
    rw [Real.norm_eq_abs]
    calc |k i| = |h i - (h i-k i)| := by ring_nf
         _ ≤ |h i|+|h i-k i| := abs_sub _ _
         _ ≤ _ := add_le_add hh hd
  have hc : |c|≤R+|b|+η := by
    calc |c| = |p*x+q*b-(p*x+q*b-c)| := by ring_nf
         _ ≤ |p*x+q*b|+|p*x+q*b-c| := abs_sub _ _
         _ ≤ (|p*x|+|q*b|)+η := add_le_add (abs_add_le ..) herr
         _ ≤ R+|b|+η := by
           simp only [abs_mul]
           linarith only [(mul_le_of_le_one_left (abs_nonneg x) hp).trans hx,mul_le_of_le_one_left (abs_nonneg b) hq]
  simp only [norm_prod_le_iff,Real.norm_eq_abs]
  constructor
  · linarith only [hk,hR,abs_nonneg b]
  constructor
  · linarith only [hp,norm_nonneg h,hη,hR,abs_nonneg b]
  constructor
  · linarith only [hq,norm_nonneg h,hη,hR,abs_nonneg b]
  · linarith only [hc,norm_nonneg h]
def nonhorizontal (h : Upper) (η : ℝ) : Set Data :=
    actualLines ∩ {t | upperSq h t.1 ≤ η^2 ∧ t.2.1≠0}
def horizontalSuccess (h : Upper) (b η : ℝ) : Prop :=
    ∃ k : Upper, ∃ s : NormalLine, present k s ∧ s.a=0 ∧ upperSq h k ≤ η^2 ∧
       |s.b*b-s.c| ≤ Real.sqrt (η^2-upperSq h k)
theorem raw_of_interval {h : Upper} {b η x : ℝ} {t : Data}
    (ht:t∈nonhorizontal h η) (hx:x∈testedInterval h b η t) : (t,x)∈rawTest h b η := by
  obtain ⟨s,he,_⟩ := (mem_actualLines t).mp ht.1
  have hp : s.a=t.2.1 := congrArg (fun w:Data => w.2.1) he
  have hq : s.b=t.2.2.1 := congrArg (fun w:Data => w.2.2.1) he
  have hc : s.c=t.2.2.2 := congrArg (fun w:Data => w.2.2.2) he
  have hi := (test_iff_interval h t.1 b η x s (hp ▸ ht.2.2)).mpr (he ▸ hx)
  have herr := (interval_iff ..).mp hi
  have hu : 0≤η^2-upperSq h t.1 := sub_nonneg.mpr ht.2.1
  have sq := (Real.le_sqrt (abs_nonneg _) hu).mp herr
  unfold errLine at sq; dsimp only at sq
  rw [sq_abs,hp,hq,hc] at sq
  exact ⟨ht.1,by change upperSq h t.1 + _ ≤ _; linarith only [sq]⟩
/-- Once the horizontal case has failed, every relative-closed family of
nonhorizontal lines has a closed tested output. This applies in particular
to each connected component; no global bound on the line parameters is used. -/
theorem closed_tested_component {h : Upper} {b η : ℝ} (hη : 0≤η)
    (hno : ¬ horizontalSuccess h b η) {C : Set (nonhorizontal h η)} (hC : IsClosed C) :
    IsClosed (⋃ t∈C, testedInterval h b η t.val) := by
  apply IsSeqClosed.isClosed
  intro xs x hm hlim
  have hw : ∀ n, ∃ t : nonhorizontal h η, t∈C ∧ xs n∈testedInterval h b η t.val :=
    fun n => by obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hm n); exact ⟨t,ht,hx⟩
  choose ts hc hx using hw
  obtain ⟨R,hR⟩ := ((continuous_abs.tendsto x).comp hlim).bddAbove_range
  let M := ‖h‖+η+R+|b|+1
  have ht (n : ℕ) : ((ts n).val,xs n) ∈ rawTest h b η := raw_of_interval (ts n).property (hx n)
  have hball (n : ℕ) : (ts n).val ∈ closedBall (0:Data) M := by
    rw [mem_closedBall,dist_zero_right]
    exact tested_norm_bound hη (hR ⟨n,rfl⟩) (ht n)
  obtain ⟨d,_,φ,hφ,hseq⟩ := (isCompact_closedBall (0:Data) M).tendsto_subseq hball
  have hxs := hlim.comp hφ.tendsto_atTop
  obtain ⟨s,he,hp,hup,hit⟩ := limit_test (hseq.prodMk_nhds hxs) (fun n=>ht (φ n))
  have hsa : s.a≠0 := by
    intro hzero
    apply hno
    exact ⟨d.1,s,hp,hzero,hup,by simpa only [intervalTest,ite_eq_left hzero] using hit⟩
  have ha : s.a=d.2.1 := congrArg (fun w:Data => w.2.1) he
  have hd : d∈nonhorizontal h η := ⟨(mem_actualLines d).mpr ⟨s,he,hp⟩,hup,ha ▸ hsa⟩
  let t : nonhorizontal h η := ⟨d,hd⟩
  have hc' : t∈C := hC.mem_of_tendsto (tendsto_subtype_rng.mpr hseq) (Eventually.of_forall fun n => hc (φ n))
  apply mem_iUnion₂.mpr
  refine ⟨t,hc',?_⟩
  change x∈testedInterval h b η d
  rw [←he]
  exact (test_iff_interval h d.1 b η x s hsa).mp hit
#print axioms closed_tested_component
#print axioms tested_norm_bound
end
end MF25.ChapterSix.HistoryJets.Oriented
end

-- ClosedSourceComponents.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
theorem closed_tested_source_component {L : Set Data} (hL : IsClosed L) {h : Upper} {b η : ℝ} (hη : 0≤η)
    (hno : ∀ k s, enc k s ∈ L → present k s → s.a=0 → upperSq h k≤η^2 → ¬ |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k)) {C : Set ((L ∩ nonhorizontal h η : Set Data))} (hC : IsClosed C) :
    IsClosed (⋃ t∈C, testedInterval h b η t.val) := by
  apply IsSeqClosed.isClosed
  intro xs x hm hlim
  have hw : ∀ n, ∃ t : (L ∩ nonhorizontal h η : Set Data), t∈C ∧ xs n∈testedInterval h b η t.val :=
    fun n => by obtain ⟨t,ht,hx⟩ := mem_iUnion₂.mp (hm n); exact ⟨t,ht,hx⟩
  choose ts hc hx using hw
  obtain ⟨R,hR⟩ := ((continuous_abs.tendsto x).comp hlim).bddAbove_range
  let M := ‖h‖+η+R+|b|+1
  have ht (n : ℕ) : ((ts n).val,xs n) ∈ rawTest h b η := raw_of_interval (ts n).property.2 (hx n)
  have hball (n : ℕ) : (ts n).val ∈ closedBall (0:Data) M := by
    rw [mem_closedBall,dist_zero_right]
    exact tested_norm_bound hη (hR ⟨n,rfl⟩) (ht n)
  obtain ⟨d,_,φ,hφ,hseq⟩ := (isCompact_closedBall (0:Data) M).tendsto_subseq hball
  have hxs := hlim.comp hφ.tendsto_atTop
  obtain ⟨s,he,hp,hup,hit⟩ := limit_test (hseq.prodMk_nhds hxs) (fun n=>ht (φ n))
  have hLd : d∈L := hL.mem_of_tendsto hseq (Eventually.of_forall fun n => (ts (φ n)).property.1)
  have hsa : s.a≠0 := by
    intro hzero
    exact hno _ _ (he ▸ hLd) hp hzero hup (by simpa only [intervalTest,ite_eq_left hzero] using hit)
  have ha : s.a=d.2.1 := congrArg (fun w:Data => w.2.1) he
  have hd : d∈nonhorizontal h η := ⟨(mem_actualLines d).mpr ⟨s,he,hp⟩,hup,ha ▸ hsa⟩
  let t : (L ∩ nonhorizontal h η : Set Data) := ⟨d,hLd,hd⟩
  have hc' : t∈C := hC.mem_of_tendsto (tendsto_subtype_rng.mpr hseq) (Eventually.of_forall fun n => hc (φ n))
  apply mem_iUnion₂.mpr
  refine ⟨t,hc',?_⟩
  change x∈testedInterval h b η d
  rw [←he]
  exact (test_iff_interval h d.1 b η x s hsa).mp hit

/-- The output of each individual parameter component is genuinely a closed
interval (possibly a ray or the real axis). A finite number of components is
not an assumption for this assertion. -/
theorem source_component_is_closed_interval {L : Set Data} (hL : IsClosed L)
    (h : Upper) (b η : ℝ) (hη : 0≤η)
    (hno : ∀ k s, enc k s ∈ L → present k s → s.a=0 → upperSq h k≤η^2 → ¬ |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k))
    (z : (L ∩ nonhorizontal h η : Set Data)) :
    let I := ⋃ t∈connectedComponent z, testedInterval h b η t.val
    IsClosed I ∧ I.OrdConnected := by
  constructor
  · exact closed_tested_source_component hL hη hno isClosed_connectedComponent
  · let T := (L ∩ nonhorizontal h η : Set Data)
    let S : Set Data := Subtype.val '' connectedComponent z
    have hS : IsPreconnected S := isPreconnected_connectedComponent.image Subtype.val continuous_subtypeVal.continuousOn
    have hp (t:Data) (ht:t∈S) : t.2.1≠0 := by obtain ⟨u,_,rfl⟩ := ht; exact u.property.2.2.2
    have e : (⋃ t∈connectedComponent z, testedInterval h b η t.val) = ⋃ t∈S, testedInterval h b η t := by
      ext x
      constructor
      · intro hx;obtain ⟨t,ht,hi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨t.val,mem_image_of_mem Subtype.val ht,hi⟩
      · intro hx;obtain ⟨t,⟨u,hu,rfl⟩,hi⟩ := mem_iUnion₂.mp hx
        exact mem_iUnion₂.mpr ⟨u,hu,hi⟩
    rw [e]
    exact interval_of_component hS hp h b η
#print axioms source_component_is_closed_interval
end
end MF25.ChapterSix.HistoryJets.Oriented
end

-- SourceNormals.lean
section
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
end

-- ActualSourceThreshold.lean
section
namespace MF25.ChapterSix.HistoryJets.Oriented
open Set Filter Metric MF25.ChapterSix.Quartic
open scoped Topology
noncomputable section
theorem present_of_source {h:Upper} {s:NormalLine} (hs: enc h s ∈ sourceNormals) : present h s :=
  fun v hv => (raw_closed_iff_source_normal h v).mpr ⟨s,hs,hv⟩
theorem source_test_tolerance (h:Upper) (a b η:ℝ) (hη:0≤η) :
    infDist (atPlane h (a,b)) (closure rawTilted) ≤ η ↔
    ∃ k:Upper, ∃ s:NormalLine, enc k s∈sourceNormals ∧ upperSq h k≤η^2 ∧
      intervalTest s a b (Real.sqrt (η^2-upperSq h k)) := by
  constructor
  · intro hx
    obtain ⟨y,hy,hd⟩ := isClosed_closure.exists_infDist_eq_dist
      (show (closure rawTilted).Nonempty from ⟨_,subset_closure (tilted_anchor 0)⟩) (atPlane h (a,b))
    obtain ⟨k,v,rfl⟩ := atPlane_cover y
    obtain ⟨s,hs,hv⟩ := (raw_closed_iff_source_normal k v).mp hy
    have hcost : upperSq h k + (errLine s (a,b))^2 ≤ η^2 := by
      rw [hd] at hx
      exact (add_le_add_right (normal_lower (w:=(a,b)) s hv) _).trans
        (by rw [←atPlane_sq];exact pow_le_pow_left₀ dist_nonneg hx 2)
    have hu : upperSq h k≤η^2 := by linarith only [hcost,sq_nonneg (errLine s (a,b))]
    refine ⟨k,s,hs,hu,(interval_iff ..).mpr ?_⟩
    apply (Real.le_sqrt (abs_nonneg _) (sub_nonneg.mpr hu)).mpr
    rw [sq_abs];linarith only [hcost]
  · rintro ⟨k,s,hs,hu,hit⟩
    exact (actual_interval_tolerance h a b η hη).mpr ⟨k,s,present_of_source hs,hu,hit⟩
theorem source_interval_components (h:Upper) (b η:ℝ) (hη:0≤η)
    (hno : ¬ ∃ k s, enc k s∈sourceNormals ∧ s.a=0 ∧ upperSq h k≤η^2 ∧
                   |s.b*b-s.c|≤Real.sqrt (η^2-upperSq h k))
    (z : (sourceNormals ∩ nonhorizontal h η : Set Data)) :
    let I := ⋃ t∈connectedComponent z, testedInterval h b η t.val
    IsClosed I ∧ I.OrdConnected := by
  apply source_component_is_closed_interval isClosed_closure h b η hη _ z
  intro k s hm _ ho hu hh
  exact hno ⟨k,s,hm,ho,hu,hh⟩
#print axioms source_test_tolerance
#print axioms source_interval_components
end
end MF25.ChapterSix.HistoryJets.Oriented
end
