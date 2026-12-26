import ActualLineTopology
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
