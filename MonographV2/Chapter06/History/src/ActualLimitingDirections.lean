import ActualLineTopology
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
