module

public import StructureCompetition.Symmetric.ComponentErrors

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}



/-- Every effective square tuple can be approximated by an independent one.
Only the frame moves, with signs fixed even at the zero slots. -/
theorem square_dense (hn : 2 ≤ n) : Dense (robustLocus (effMap 𝕜 n n)) := by
  intro A
  let X : Matrix (Fin n) (Fin n) 𝕜 := Matrix.of fun i j => atomDir (A j) i
  let Z := fun t : ℝ => algebraMap 𝕜 (Matrix (Fin n) (Fin n) 𝕜) (t : 𝕜) - (-X)
  let P : ℝ → Raw 𝕜 n n := fun t j => (atomSignReal (A j), (Z t).col j)
  have h0 : collapse (P 0) = A := by
    funext j
    have he : (Z 0).col j = atomDir (A j) := by simp [Z]; rfl
    simp only [collapse, P, he, mkAtom_dir]
  have hz : Continuous Z := by
    have h : Z = fun t : ℝ => (t : 𝕜) • (1 : Matrix (Fin n) (Fin n) 𝕜) - (-X) := by
      funext t; unfold Z; rw [Algebra.algebraMap_eq_smul_one]
    rw [h]
    exact ((RCLike.continuous_ofReal (K := 𝕜)).smul (continuous_const (y := (1 : Matrix (Fin n) (Fin n) 𝕜)))).sub continuous_const
  have hc : Continuous P := continuous_pi fun j => continuous_const.prodMk
    (continuous_pi fun i => (continuous_apply j).comp ((continuous_apply i).comp hz))
  have ht : Tendsto (fun t => collapse (P t)) (𝓝[≠] (0 : ℝ)) (𝓝 A) := by
    have h := (continuous_collapse.comp hc).continuousWithinAt
      (s := {0}ᶜ) (x := 0)
    simpa only [ContinuousWithinAt, Function.comp_def, h0] using h
  have hf : {t : ℝ | (t : 𝕜) ∈ spectrum 𝕜 (-X)}.Finite :=
    (Matrix.finite_spectrum (-X)).preimage RCLike.ofReal_injective.injOn
  apply mem_closure_of_tendsto ht
  filter_upwards [hf.eventually_cofinite_notMem.filter_mono (nhdsNE_le_cofinite 0)] with t hbad
  have hu : IsUnit (Z t) := by
    change (t : 𝕜) ∉ spectrum 𝕜 (-X) at hbad
    exact not_not.mp (spectrum.mem_iff.not.mp hbad)
  apply (robust_iff_full_rank hn le_rfl _).mpr
  apply (raw_full_rank_iff (P t)).mpr
  refine ⟨(frame_rank_iff _).mp ?_, fun j => by simp [P, atomSignReal]; split <;> norm_num⟩
  change (Z t).rank = n
  rw [Matrix.rank_of_isUnit _ hu, Fintype.card_fin]

/-- Add an arbitrary spare atom on the left. -/
def prepend (x : RankOneAtom 𝕜 n) (A : Fin m → RankOneAtom 𝕜 n) :
    Fin (m+1) → RankOneAtom 𝕜 n := Fin.cons x A

lemma continuous_prepend :
    Continuous (fun p : RankOneAtom 𝕜 n × (Fin m → RankOneAtom 𝕜 n) => prepend p.1 p.2) := by
  apply continuous_pi
  intro k
  cases k using Fin.cases with
  | zero => exact continuous_fst
  | succ j => exact (continuous_apply j).comp continuous_snd

lemma prepend_sum (x : RankOneAtom 𝕜 n) (A : Fin m → RankOneAtom 𝕜 n) :
    effMap 𝕜 n (m+1) (prepend x A) = x.1 + effMap 𝕜 n m A := by
  rw [effMap_succ]; rfl

theorem rankLocus_univ (h : n ≤ m) : rankLocus 𝕜 n m = Set.univ := by
  apply Set.eq_univ_of_forall
  intro Y
  exact (Matrix.rank_le_card_width Y.1).trans (by simpa using h)

theorem prepend_robust (hn : n ≤ m) (x : RankOneAtom 𝕜 n)
    {A : Fin m → RankOneAtom 𝕜 n} (ha : A ∈ robustLocus (effMap 𝕜 n m)) :
    prepend x A ∈ robustLocus (effMap 𝕜 n (m+1)) := by
  have hc : Continuous (@Fin.tail m (fun _ => RankOneAtom 𝕜 n)) :=
    continuous_pi fun j => continuous_apply j.succ
  have hU := (isOpen_robustLocus (effMap 𝕜 n m)).preimage hc
  refine interior_maximal ?_ hU (show Fin.tail (prepend x A) ∈ robustLocus _ from ha)
  intro B hb U hu
  have hcont : Continuous (prepend (m := m) (B 0)) :=
    continuous_prepend.comp (continuous_const.prodMk continuous_id)
  have hpre : prepend (B 0) ⁻¹' U ∈ 𝓝 (Fin.tail B) :=
    hcont.continuousAt.preimage_mem_nhds (by simpa only [prepend, Fin.cons_self_tail] using hu)
  have h := robustLocus_subset_openLocus (effMap 𝕜 n m) hb _ hpre
  rw [closure_range_effMap, rankLocus_univ hn, nhdsWithin_univ] at h
  rw [closure_range_effMap, rankLocus_univ (by omega), nhdsWithin_univ, effMap_succ]
  have him := (Homeomorph.addLeft (B 0).1).isOpenMap.image_mem_nhds h
  apply mem_of_superset him
  rintro _ ⟨_,⟨C,hC,rfl⟩,rfl⟩
  exact ⟨prepend (B 0) C, hC, prepend_sum _ _⟩

lemma prepend_dense (h : Dense (robustLocus (effMap 𝕜 n m))) :
    Dense ((fun p : RankOneAtom 𝕜 n × (Fin m → RankOneAtom 𝕜 n) => prepend p.1 p.2) ''
      (Set.univ ×ˢ robustLocus (effMap 𝕜 n m))) :=
  (Fin.consEquiv (fun _ => RankOneAtom 𝕜 n) (n := m)).surjective.denseRange.dense_image
    continuous_prepend (dense_univ.prod h)

theorem robust_permute (e : Equiv.Perm (Fin m)) {A : Fin m → RankOneAtom 𝕜 n}
    (ha : A ∈ robustLocus (effMap 𝕜 n m)) :
    A ∘ e ∈ robustLocus (effMap 𝕜 n m) := by
  have hc (r : Equiv.Perm (Fin m)) : Continuous (fun B : Fin m → RankOneAtom 𝕜 n => B ∘ r) :=
    continuous_pi fun i => continuous_apply (r i)
  have hs (B : Fin m → RankOneAtom 𝕜 n) (r : Equiv.Perm (Fin m)) :
      effMap 𝕜 n m (B ∘ r) = effMap 𝕜 n m B := Equiv.sum_comp r fun i => (B i).1
  have he (B : Fin m → RankOneAtom 𝕜 n) : B ∘ e.symm ∘ e = B := by ext; simp
  have hu := (isOpen_robustLocus (effMap 𝕜 n m)).preimage (hc e.symm)
  refine interior_maximal ?_ hu (show (A ∘ e) ∘ e.symm ∈ robustLocus _ by simpa [Function.comp_def] using ha)
  intro B hb U hU
  have hv : (fun C => C ∘ e) ⁻¹' U ∈ 𝓝 (B ∘ e.symm) :=
    (hc e).continuousAt.preimage_mem_nhds (by change U ∈ 𝓝 (B ∘ e.symm ∘ e); rwa [he])
  have h := robustLocus_subset_openLocus (effMap 𝕜 n m) hb _ hv
  rw [hs] at h
  apply mem_of_superset h
  rintro _ ⟨C,hC,rfl⟩
  exact ⟨C ∘ e,hC,hs _ _⟩

lemma vary_spare (hn : n ≤ m) {A B : Fin m → RankOneAtom 𝕜 n}
    (h : JoinedIn (robustLocus (effMap 𝕜 n m)) A B) (x y : RankOneAtom 𝕜 n) :
    JoinedIn (robustLocus (effMap 𝕜 n (m+1))) (prepend x A) (prepend y B) := by
  have hp := (isPathConnected_rankOneAtom.joinedIn x trivial y trivial).prod h
  apply (hp.map continuous_prepend.continuousOn).mono
  rintro _ ⟨⟨z,C⟩,hz,rfl⟩
  exact prepend_robust hn z hz.2

lemma replace_with_spare (hn : n ≤ m) {A : Fin m → RankOneAtom 𝕜 n}
    (ha : A ∈ robustLocus (effMap 𝕜 n m)) (i : Fin m) (b x : RankOneAtom 𝕜 n) :
    JoinedIn (robustLocus (effMap 𝕜 n (m+1))) (prepend x A)
      (prepend (A i) (Function.update A i b)) := by
  refine (vary_spare hn (JoinedIn.refl ha) x (A i)).trans ?_
  let e := Equiv.swap (0 : Fin (m+1)) i.succ
  let swap := fun C : Fin (m+1) → RankOneAtom 𝕜 n => C ∘ e
  have hc : Continuous swap := continuous_pi fun j => continuous_apply (e j)
  have he (z : RankOneAtom 𝕜 n) : swap (prepend z A) = prepend (A i) (Function.update A i z) := by
    funext j
    cases j using Fin.cases with
    | zero => simp [swap, prepend, e]
    | succ j =>
      by_cases h : j = i
      · subst j; simp [swap, prepend, e]
      · simp [swap, prepend, e, Equiv.swap_apply_def, h, Function.update_of_ne]
  have hp := (vary_spare hn (JoinedIn.refl ha) (A i) b).map hc.continuousOn
  rw [he, he, Function.update_eq_self] at hp
  apply hp.mono
  rintro _ ⟨C,hC,rfl⟩
  exact robust_permute e hC

lemma flip_robust (h2 : 2 ≤ m) (hm : m ≤ n) {A : Fin m → RankOneAtom 𝕜 n}
    (ha : A ∈ robustLocus (effMap 𝕜 n m)) (i : Fin m) :
    Function.update A i (smulAtom (-1) (A i)) ∈ robustLocus (effMap 𝕜 n m) := by
  let P : Raw 𝕜 n m := fun j =>
    (if j = i then -atomSignReal (A j) else atomSignReal (A j), atomDir (A j))
  have he : Function.update A i (smulAtom (-1) (A i)) = collapse P := by
    funext j
    by_cases h : j = i
    · subst j
      apply Subtype.ext
      simp only [collapse, Function.update_self, P, ite_true, mkAtom_coe, smulAtom]
      rw [neg_smul (1 : ℝ) (A i).val, one_smul, neg_smul (atomSignReal (A i)) (rankOne (atomDir (A i))), ← atom_eq_signReal_smul_rankOne_dir (robust_no_zero h2 hm ha i)]
    · simp [collapse, P, h, mkAtom_dir]
  rw [he, robust_iff_full_rank h2 hm]
  apply (raw_full_rank_iff P).mpr
  refine ⟨(robust_iff_independent h2 hm _).mp ha, fun j => ?_⟩
  dsimp only [P, atomSignReal]; split_ifs <;> norm_num

lemma word_flip {A : Fin m → RankOneAtom 𝕜 n} (i : Fin m) (hi : A i ≠ 0) :
    word (Function.update A i (smulAtom (-1) (A i))) i = !(word A i) := by
  have he : atomTrace (smulAtom (-1) (A i)) = -atomTrace (A i) := by
    simp [atomTrace, smulAtom]
  have hne := (atomTrace_ne_zero_iff _).mpr hi
  simp only [word, atomSignBool, Function.update_self, he]
  rcases lt_or_gt_of_ne hne with h|h
  · simp [h,not_lt.mpr h.le]
  · simp [h,not_lt.mpr h.le]

theorem joined_spare (hn : 2 ≤ n) {A B : Fin n → RankOneAtom 𝕜 n}
    (ha : A ∈ robustLocus (effMap 𝕜 n n)) (hb : B ∈ robustLocus (effMap 𝕜 n n))
    (x y : RankOneAtom 𝕜 n) :
    JoinedIn (robustLocus (effMap 𝕜 n (n+1))) (prepend x A) (prepend y B) := by
  have aux (D : Finset (Fin n)) : ∀ C ∈ robustLocus (effMap 𝕜 n n), ∀ z,
      (∀ j, j ∉ D → word C j = word B j) →
        JoinedIn (robustLocus (effMap 𝕜 n (n+1))) (prepend z C) (prepend y B) := by
    induction D using Finset.induction_on with
    | empty =>
      intro C hc z he
      have hw : word C = word B := funext fun j => he j (by simp)
      have hp := (wordFiber_pathConnected (𝕜 := 𝕜) hn le_rfl (word B)).joinedIn
        C ⟨hc,hw⟩ B ⟨hb,rfl⟩
      exact vary_spare le_rfl (hp.mono fun _ h => h.1) z y
    | @insert i D _ ih =>
      intro C hc z he
      by_cases h : word C i = word B i
      · refine ih C hc z fun j hj => ?_
        by_cases e : j = i
        · rwa [e]
        · exact he j (by simp [e,hj])
      refine (replace_with_spare le_rfl hc i (smulAtom (-1) (C i)) z).trans
        (ih _ (flip_robust hn le_rfl hc i) _ ?_)
      intro j hj
      by_cases e : j = i
      · subst j
        rw [word_flip i (robust_no_zero hn le_rfl hc i)]
        revert h; cases word C i <;> cases word B i <;> simp
      · simp only [word, Function.update_of_ne e]
        exact he j (by simp [e,hj])
  exact aux Finset.univ A ha x fun j hj => (hj (Finset.mem_univ _)).elim

theorem spare_connected_dense (hn : 2 ≤ n) (hm : n < m) :
    IsConnected (robustLocus (effMap 𝕜 n m)) ∧ Dense (robustLocus (effMap 𝕜 n m)) := by
  induction m, hm using Nat.le_induction with
  | base =>
    have hd := prepend_dense (square_dense (𝕜 := 𝕜) hn)
    obtain ⟨A,ha⟩ := (square_dense (𝕜 := 𝕜) hn).nonempty
    let a := prepend 0 A
    let R := robustLocus (effMap 𝕜 n (n+1))
    have hra : a ∈ R := prepend_robust le_rfl 0 ha
    have hd' : Dense (pathComponentIn R a) := by
      apply hd.mono
      rintro _ ⟨⟨x,B⟩, hB, rfl⟩
      exact joined_spare hn ha hB.2 0 x
    exact ⟨(isPathConnected_pathComponentIn hra).isConnected.subset_closure
      pathComponentIn_subset (fun x _ => hd' x), hd'.mono pathComponentIn_subset⟩
  | succ k hk ih =>
    obtain ⟨hc,hd⟩ := ih
    have hh := ((isPathConnected_rankOneAtom (𝕜 := 𝕜) (n := n)).isConnected.prod hc).image
      _ continuous_prepend.continuousOn
    have hs : (fun p : RankOneAtom 𝕜 n × (Fin k → RankOneAtom 𝕜 n) => prepend p.1 p.2) ''
        (Set.univ ×ˢ robustLocus (effMap 𝕜 n k)) ⊆ robustLocus (effMap 𝕜 n (k+1)) := by
      rintro _ ⟨⟨x,B⟩,hB,rfl⟩
      exact prepend_robust (by omega) x hB.2
    exact ⟨hh.subset_closure hs (fun z _ => prepend_dense hd z), (prepend_dense hd).mono hs⟩

theorem theorem1_spare (hn : 2 ≤ n) (hm : n < m) :
    IsConnected (robustLocus (effMap 𝕜 n m)) ∧
      closure (effMap 𝕜 n m '' robustLocus (effMap 𝕜 n m)) = Set.univ := by
  obtain ⟨hc,hd⟩ := spare_connected_dense (𝕜 := 𝕜) hn hm
  refine ⟨hc,Set.eq_univ_of_forall fun Y => ?_⟩
  have hy : Y ∈ Set.range (effMap 𝕜 n m) := by
    rw [range_effMap_eq_rankLocus, rankLocus_univ hm.le]; trivial
  obtain ⟨A,rfl⟩ := hy
  exact image_closure_subset_closure_image (continuous_effMap m) ⟨A,hd A,rfl⟩

theorem spare_component (hn : 2 ≤ n) (hm : n < m) :
    Nonempty (ConnectedComponents (robustLocus (effMap 𝕜 n m))) ∧
    Subsingleton (ConnectedComponents (robustLocus (effMap 𝕜 n m))) := by
  have h := (theorem1_spare (𝕜 := 𝕜) hn hm).1
  obtain ⟨A,hA⟩ := h.nonempty
  let inst := isPreconnected_iff_preconnectedSpace.mp h.isPreconnected
  exact ⟨⟨ConnectedComponents.mk ⟨A,hA⟩⟩, inferInstance⟩

theorem spare_output (hn : 2 ≤ n) (hm : n < m)
    (c : ConnectedComponents (robustLocus (effMap 𝕜 n m))) :
    outputs 𝕜 n m c = Set.univ := by
  let inst := (spare_component (𝕜 := 𝕜) hn hm).2
  have he : componentSet (effMap 𝕜 n m) c = robustLocus (effMap 𝕜 n m) :=
    Set.Subset.antisymm (componentSet_subset_robustLocus _ _) fun _ hx =>
      ⟨hx, Subsingleton.elim _ _⟩
  rw [outputs, he, (theorem1_spare hn hm).2]

theorem spare_errors (hn : 2 ≤ n) (hm : n < m) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (outputs 𝕜 n m) = 0 ∧
    WithNorm.W_norm N (outputs 𝕜 n m) 1 = 0 := by
  obtain ⟨hne,-⟩ := spare_component (𝕜 := 𝕜) hn hm
  let U : Unit → Set (HermMat 𝕜 n) := fun _ => Set.univ
  have he (c) : outputs 𝕜 n m c = U () := spare_output hn hm c
  have hK : (Metric.sphere (0 : WithNorm N) 1).Nonempty := by
    let Y : HermMat 𝕜 n := HermMat.diag (fun _ => 1)
    have hY : Y ≠ 0 := by
      intro h0
      let i : Fin n := ⟨0,by omega⟩
      have := congrArg (fun M : HermMat 𝕜 n => M.1 i i) h0
      simp [Y] at this
    have hNY := N.pos_of_ne_zero hY
    exact ⟨WithNorm.ofX N ((N Y)⁻¹ • Y), (mem_sphere_ofX_iff N _).mpr (by
      rw [N.map_smul', abs_of_pos (inv_pos.mpr hNY), inv_mul_cancel₀ hNY.ne'])⟩
  have hcomp : (∀ j ≥ 1, WithNorm.W_norm N (outputs 𝕜 n m) j = WithNorm.W_norm N U j) ∧
      WithNorm.W_inf_norm N (outputs 𝕜 n m) = WithNorm.W_inf_norm N U := by
    apply W_eq_of_mutual_domination _ _ (isCompact_sphere _ _) hK
    · intro c; rw [he]; exact ⟨_,0,trivial,rfl⟩
    · exact fun _ => ⟨_,0,trivial,rfl⟩
    · intro c; exact ⟨(),by simp only [closedAttainable, he, Set.Subset.rfl]⟩
    · intro u
      obtain ⟨c⟩ := hne
      exact ⟨c, by simp only [closedAttainable, he, U, Set.Subset.rfl]⟩
  rw [hcomp.1 1 le_rfl, hcomp.2]
  exact schatten_m_gt_n _ (by omega)

end StructureCompetition.RankOneAtom
