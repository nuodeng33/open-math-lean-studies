module

public import StructureCompetition.Symmetric.RawThinNative

/-!
# All effective budgets in the native robust and stable menu interfaces

The codomain is changed to the requested real norm *before* constructing
the robust locus, the stable core and their components. All statements
are for the real symmetric and complex Hermitian models.
-/

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}

/-- At each positive budget, outputs of robust parameters are dense in
the joint target. -/
theorem effective_robust_dense_output (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n) (hm : 1 ≤ m) :
    closure (effMap 𝕜 n m '' robustLocus (effMap 𝕜 n m)) =
      closure (Set.range (effMap 𝕜 n m)) := by
  rcases eq_or_lt_of_le hm with h | h
  · subst m; rw [robustLocus_one,Set.image_univ]
  rcases le_or_gt m n with hmn | hmn
  · obtain ⟨g,hg⟩ := dense_component_upper_bound 𝕜 h hmn
    apply Set.Subset.antisymm (closure_mono (Set.image_subset_range _ _))
    rw [← hg]
    exact closure_mono (Set.iUnion_subset fun _ => Set.image_mono
      (componentSet_subset_robustLocus _ _))
  · rw [(theorem1_spare hn hmn).2,closure_range_effMap,rankLocus_univ hmn.le]

theorem effective_native_outputs (N : RealNorm (HermMat 𝕜 n)) :
    let f := WithNorm.ofX N ∘ effMap 𝕜 n m
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K = WithNorm.W_inf_norm N (outputs 𝕜 n m) ∧
    ∀ j, W_R f K j = WithNorm.W_norm N (outputs 𝕜 n m) j :=
  robust_norm_menus N (effMap 𝕜 n m)

/-- All budgets in a single statement, including the genuinely connected
one-slot model and the stable policy at arbitrary positive menu capacity. -/
theorem effective_native_summary (hn : 2 ≤ n) (hm : 1 ≤ m) (N : RealNorm (HermMat 𝕜 n)) :
    let f := WithNorm.ofX N ∘ effMap 𝕜 n m
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K = W_inf_target f K ∧
    W_inf_M f K = W_inf_target f K ∧
    (∀ j ≥ 1, W_M f K j = W_inf_target f K) ∧
    (m = 1 → ∀ j ≥ 1, W_R f K j = W_inf_R f K) ∧
    (2 ≤ m → m ≤ n → W_inf_R f K = WithNorm.W_inf_norm N (sigFamily 𝕜 n m) ∧
      ∀ j ≥ 1, W_R f K j = WithNorm.W_norm N (sigFamily 𝕜 n m) j) ∧
    (n < m → W_inf_R f K = 0 ∧ ∀ j ≥ 1, W_R f K j = 0) := by
  obtain ⟨hi,hj⟩ := effective_native_outputs (m := m) N
  obtain ⟨hr,hs⟩ := adaptive_post_homeomorph (normHomeomorph N) (effMap 𝕜 n m)
    (Metric.sphere (0 : WithNorm N) 1) (effective_robust_dense_output 𝕜 hn hm)
  refine ⟨hr,hs,stable_native_norm hn N,?_,?_,?_⟩
  · intro he j h
    subst m
    exact (hj j).trans ((one_all_menus N j h).1.trans hi.symm)
  · intro h2 hl
    obtain ⟨h,ha⟩ := component_errors h2 hl N
    exact ⟨hi.trans ha,fun j hp => (hj j).trans (h j hp)⟩
  · intro hl
    exact ⟨hi.trans (spare_errors hn hl N).1, fun j hp =>
      (hj j).trans (spare_all_menus hn hl N j hp)⟩

/-- The exact powers for one robust strategy and unrestricted adaptation.
At m=1 both errors come from the same component, independently of sign. -/
theorem effective_native_schatten (𝕜 : Type*) [RCLike 𝕜]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (t : ℝ) (ht : 1 ≤ t) :
    let N := schattenNorm 𝕜 n t ht
    let f := WithNorm.ofX N ∘ effMap 𝕜 n m
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K ^ t = (if m ≤ n then 1 - (m : ℝ) / n else 0) ∧
    W_R f K 1 ^ t = (if m ≤ n then
      1 - ((if m = 1 then 1 else m / 2 : ℕ) : ℝ) / n else 0) := by
  let N := schattenNorm 𝕜 n t ht
  obtain ⟨hi,hj⟩ := effective_native_outputs (m := m) N
  dsimp only
  rw [hi,hj 1]
  rcases le_or_gt m n with h | h
  · rw [ite_eq_left h,ite_eq_left h]
    by_cases h1 : m = 1
    · subst m
      simpa using one_schatten 𝕜 (show 1 ≤ n by omega) t ht 1 le_rfl
    · rw [ite_eq_right h1]
      exact component_schatten 𝕜 (by omega) h t ht
  · obtain ⟨ha,hb⟩ := spare_errors hn h N
    rw [ite_eq_right h.not_ge,ite_eq_right h.not_ge,ha,hb,Real.zero_rpow (by linarith : t ≠ 0)]
    exact ⟨rfl,rfl⟩

theorem effective_native_square_gap (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    let f := WithNorm.ofX N ∘ effMap 𝕜 n n
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K = 0 ∧ 0 < W_R f K 1 := by
  obtain ⟨hi,hj⟩ := effective_native_outputs (m := n) N
  dsimp only
  rw [hi,hj 1]
  exact component_every_norm_gap hn N

/-- Strict advantage in every finite Schatten norm occurs exactly at
the middle budgets. -/
theorem effective_native_schatten_gap_iff (𝕜 : Type*) [RCLike 𝕜]
    (hn : 2 ≤ n) (hm : 1 ≤ m) (t : ℝ) (ht : 1 ≤ t) :
    let N := schattenNorm 𝕜 n t ht
    let f := WithNorm.ofX N ∘ effMap 𝕜 n m
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K < W_R f K 1 ↔ 2 ≤ m ∧ m ≤ n := by
  let N := schattenNorm 𝕜 n t ht
  obtain ⟨_,_,_,hone,_,hspare⟩ := effective_native_summary hn hm N
  constructor
  · intro h
    by_contra! hb
    by_cases h1 : m = 1
    · exact h.ne (hone h1 1 le_rfl).symm
    · obtain ⟨hi,hj⟩ := hspare (hb (by omega))
      exact h.ne (hi.trans (hj 1 le_rfl).symm)
  · rintro ⟨h2,hl⟩
    rcases hl.eq_or_lt with he | h
    · subst m
      obtain ⟨hi,hj⟩ := effective_native_square_gap hn N
      exact hi.trans_lt hj
    obtain ⟨ha,hb⟩ := effective_native_outputs (m := m) N
    obtain ⟨hc,hd⟩ := raw_thin_errors h2 h N
    exact (ha.trans hc.symm).trans_lt
      ((raw_thin_schatten_gap 𝕜 h2 h t ht).trans_eq ((hd 1).trans (hb 1).symm))

private lemma herm_nontrivial (𝕜 : Type*) [RCLike 𝕜] (hn : 0 < n) :
    Nontrivial (HermMat 𝕜 n) := by
  refine ⟨⟨HermMat.diag (fun _ => 1),0,fun h => ?_⟩⟩
  have he := congrArg (fun Y : HermMat 𝕜 n => Y.1 ⟨0,hn⟩ ⟨0,hn⟩) h
  simp at he

private lemma signature_zero (p : Fin (m+1)) :
    (0 : HermMat 𝕜 n) ∈ sigFamily 𝕜 n m p := by
  simp [sigFamily,sigLocus,posIndex,negIndex,eigDesc_zero]

private lemma signature_cone (p : Fin (m+1)) (t : ℝ) (ht : 0 ≤ t) (Y : HermMat 𝕜 n)
    (h : Y ∈ sigFamily 𝕜 n m p) : t • Y ∈ sigFamily 𝕜 n m p := by
  constructor
  · refine le_trans ?_ h.1
    apply Finset.card_le_card
    refine Finset.monotone_filter_right _ fun i _ hi => ?_
    rw [eigDesc_smul_nonneg ht] at hi
    exact lt_of_not_ge fun h' => hi.not_ge (mul_nonpos_of_nonneg_of_nonpos ht h')
  · refine le_trans ?_ h.2
    apply Finset.card_le_card
    refine Finset.monotone_filter_right _ fun i _ hi => ?_
    rw [eigDesc_smul_nonneg ht] at hi
    exact lt_of_not_ge fun h' => hi.not_ge (mul_nonneg ht h')

private lemma missing_signature {j : ℕ} (hj : j ≤ n)
    (T : Finset (Fin (n+1))) (ht : T.card ≤ j) : ∃ p, p ∉ T := by
  obtain ⟨p,_,hp⟩ := Finset.exists_mem_notMem_of_card_lt_card (s := T) (t := Finset.univ)
    (by rw [Finset.card_fin]; omega)
  exact ⟨p,hp⟩

/-- At the square budget the operator-norm minimax error is one at
every positive menu capacity smaller than the number of signatures. -/
theorem square_short_opNorm_menus (𝕜 : Type*) [RCLike 𝕜] {j : ℕ} (hj : 1 ≤ j) (h : j ≤ n) :
    WithNorm.W_norm (opNormHerm 𝕜 n) (sigFamily 𝕜 n n) j = 1 := by
  let N := opNormHerm 𝕜 n
  let S := fun p => WithNorm.ofX N '' sigFamily 𝕜 n n p
  obtain ⟨T,ht,hc,he⟩ := exists_attaining_menu S (Metric.sphere (0 : WithNorm N) 1) hj
  obtain ⟨p,hp⟩ := missing_signature h T hc
  exact he.symm.trans (opNorm_m_eq_n_omitting_signature (by omega) T ht p hp)

/-- Below the square budget no positive menu size improves the
operator-norm error. -/
theorem thin_opNorm_menus (𝕜 : Type*) [RCLike 𝕜] (hm : m < n) {j : ℕ} (hj : 1 ≤ j) :
    WithNorm.W_norm (opNormHerm 𝕜 n) (sigFamily 𝕜 n m) j = 1 := by
  let inst : Nontrivial (HermMat 𝕜 n) := herm_nontrivial 𝕜 (by omega)
  let N := opNormHerm 𝕜 n
  let S := fun p => WithNorm.ofX N '' sigFamily 𝕜 n m p
  let K := Metric.sphere (0 : WithNorm N) 1
  have hk : IsCompact K := isCompact_sphere _ _
  have he : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  obtain ⟨hi,ho⟩ := opNorm_m_lt_n (𝕜 := 𝕜) hm
  exact le_antisymm ((W_antitone S hk he le_rfl hj).trans ho.le)
    (hi.ge.trans (W_inf_le_W S hk he (fun p => ⟨_,0,signature_zero p,rfl⟩) hj))

/-- Coverage by all n+1 signatures gives error zero, for every real norm. -/
theorem square_full_menus (hn : 0 < n) (N : RealNorm (HermMat 𝕜 n))
    {j : ℕ} (hj : n < j) : WithNorm.W_norm N (sigFamily 𝕜 n n) j = 0 := by
  let inst : Nontrivial (HermMat 𝕜 n) := herm_nontrivial 𝕜 hn
  let S := fun p => WithNorm.ofX N '' sigFamily 𝕜 n n p
  let K := Metric.sphere (0 : WithNorm N) 1
  have hk : IsCompact K := isCompact_sphere _ _
  have he : K.Nonempty := NormedSpace.sphere_nonempty.mpr zero_le_one
  have hp : 1 ≤ j := by omega
  refine le_antisymm ?_ (le_csInf (W_set_nonempty S K hp) ?_)
  · apply (W_le_iff_closed_nbhd_cover S hk he hp 0).mpr
    refine ⟨Finset.univ,Finset.univ_nonempty,by rw [Finset.card_fin]; omega,?_⟩
    intro x _
    have hx : WithNorm.toX N x ∈ ⋃ p, sigFamily 𝕜 n n p := by
      rw [iUnion_sigFamily_eq_rankLocus,rankLocus_univ le_rfl]; trivial
    obtain ⟨p,hp⟩ := Set.mem_iUnion.mp hx
    exact Set.mem_iUnion₂.mpr ⟨p,Finset.mem_univ _,(Metric.infDist_zero_of_mem
      (show x ∈ closure (S p) from subset_closure ⟨_,hp,rfl⟩)).le⟩
  · rintro _ ⟨T,hT,_,rfl⟩
    exact menuErr_nonneg S hk he T hT

/-- The private-signature obstruction is valid for every norm and
every positive capacity at most n. -/
theorem square_short_menus_gap (hn : 0 < n) (N : RealNorm (HermMat 𝕜 n))
    {j : ℕ} (hj : 1 ≤ j) (h : j ≤ n) :
    WithNorm.W_inf_norm N (sigFamily 𝕜 n n) < WithNorm.W_norm N (sigFamily 𝕜 n n) j := by
  let inst : Nontrivial (HermMat 𝕜 n) := herm_nontrivial 𝕜 hn
  apply (theorem3_norm_robust_strict_advantage (sigFamily 𝕜 n n) (fun p => isClosed_sigLocus n p)
    signature_zero signature_cone hj).mpr _ N
  refine ⟨iUnion_sigFamily_eq_rankLocus.trans (rankLocus_univ le_rfl),?_⟩
  intro T _ ht he
  obtain ⟨p,hp⟩ := missing_signature h T ht
  obtain ⟨Y,_,hy⟩ := private_signature (𝕜 := 𝕜) p le_rfl
  have hY : Y ∈ ⋃ q ∈ T, sigFamily 𝕜 n n q := by rw [he]; trivial
  obtain ⟨q,hq,hY⟩ := Set.mem_iUnion₂.mp hY
  exact hp ((hy q).mp hY ▸ hq)

/-- All-norm threshold for *actual* square robust components. -/
theorem effective_native_square_threshold (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n))
    {j : ℕ} (hj : 1 ≤ j) :
    let f := WithNorm.ofX N ∘ effMap 𝕜 n n
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K = 0 ∧ (0 < W_R f K j ↔ j ≤ n) ∧ (W_R f K j = 0 ↔ n < j) := by
  obtain ⟨_,_,_,_,hs,_⟩ := effective_native_summary hn (show 1 ≤ n by omega) N
  obtain ⟨hi,hf⟩ := hs hn le_rfl
  have h0 := (every_norm_strict_gap_m_eq_n hn N).1
  dsimp only
  rw [hi,hf j hj,h0]
  rcases le_or_gt j n with h | h
  · have hp := square_short_menus_gap (by omega) N hj h
    rw [h0] at hp
    exact ⟨rfl,iff_of_true hp h,iff_of_false hp.ne' h.not_gt⟩
  · rw [square_full_menus (by omega) N h]
    exact ⟨rfl,iff_of_false (lt_irrefl _) h.not_ge,iff_of_true rfl h⟩

/-- Operator-norm error for every positive budget and every positive
menu capacity. At m=n the first zero menu has exactly n+1 labels. -/
theorem effective_native_opNorm (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n)
    (hm : 1 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    let N := opNormHerm 𝕜 n
    let f := WithNorm.ofX N ∘ effMap 𝕜 n m
    let K := Metric.sphere (0 : WithNorm N) 1
    W_inf_R f K = (if m < n then 1 else 0) ∧
      W_R f K j = (if m < n ∨ m = n ∧ j ≤ n then 1 else 0) := by
  let N := opNormHerm 𝕜 n
  obtain ⟨_,_,_,_,hs,hspare⟩ := effective_native_summary hn hm N
  dsimp only
  rcases lt_trichotomy m n with h | h | h
  · rw [ite_eq_left h,ite_eq_left (Or.inl h)]
    rcases hm.eq_or_lt with he | he
    · subst m
      obtain ⟨hi,hf⟩ := effective_native_outputs (m := 1) N
      obtain ⟨ha,hb⟩ := one_opNorm 𝕜 hn j hj
      exact ⟨hi.trans ha,(hf j).trans hb⟩
    · obtain ⟨hi,hf⟩ := hs he h.le
      exact ⟨hi.trans (opNorm_m_lt_n h).1,(hf j hj).trans (thin_opNorm_menus 𝕜 h hj)⟩
  · subst m
    obtain ⟨hi,hf⟩ := hs hn le_rfl
    rw [ite_eq_right (lt_irrefl _),hi,hf j hj]
    refine ⟨(every_norm_strict_gap_m_eq_n hn N).1,?_⟩
    rcases le_or_gt j n with h | h
    · rw [ite_eq_left (Or.inr ⟨rfl,h⟩)]
      exact square_short_opNorm_menus 𝕜 hj h
    · rw [ite_eq_right (by omega)]
      exact square_full_menus (by omega) N h
  · obtain ⟨hi,hf⟩ := hspare h
    rw [ite_eq_right h.not_gt,ite_eq_right (by omega)]
    exact ⟨hi,hf j hj⟩

/-- A strict gap at fixed capacity survives every real norm exactly
at the square budget with fewer labels than signatures. -/
theorem effective_native_every_norm_gap_iff (𝕜 : Type*) [RCLike 𝕜] (hn : 2 ≤ n)
    (hm : 1 ≤ m) {j : ℕ} (hj : 1 ≤ j) :
    (∀ N : RealNorm (HermMat 𝕜 n),
      let f := WithNorm.ofX N ∘ effMap 𝕜 n m
      let K := Metric.sphere (0 : WithNorm N) 1
      W_inf_R f K < W_R f K j) ↔ m = n ∧ j ≤ n := by
  constructor
  · intro h
    have hg := h (opNormHerm 𝕜 n)
    obtain ⟨hi,hf⟩ := effective_native_opNorm 𝕜 hn hm hj
    dsimp only at hg
    rw [hi,hf] at hg
    split_ifs at hg <;> norm_num at hg
    omega
  · rintro ⟨rfl,h⟩ N
    obtain ⟨hi,hf,_⟩ := effective_native_square_threshold hn N hj
    exact hi.trans_lt (hf.mpr h)

end StructureCompetition.RankOneAtom
