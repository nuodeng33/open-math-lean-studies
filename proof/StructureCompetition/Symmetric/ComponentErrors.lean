module

public import StructureCompetition.Symmetric.FramePaths

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}



/-- The family associated to the actual connected components, before
removing duplicate closed outputs. -/
noncomputable def outputs (𝕜 : Type*) [RCLike 𝕜] (n m : ℕ)
    (c : ConnectedComponents (robustLocus (effMap 𝕜 n m))) : Set (HermMat 𝕜 n) :=
  closure (effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) c)

theorem output_signature (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    ∃ f : ConnectedComponents (robustLocus (effMap 𝕜 n m)) → Fin (m+1),
      Function.Surjective f ∧ ∀ c, outputs 𝕜 n m c = sigFamily 𝕜 n m (f c) := by
  obtain ⟨e,he⟩ := component_classification 𝕜 h2 hm
  refine ⟨fun c => ⟨weight (e c), Nat.lt_succ_of_le (weight_le _)⟩, ?_, fun c => (he c).2⟩
  intro p
  let s : Fin m → Bool := fun i => decide (i.val < p.val)
  refine ⟨e.symm s, Fin.ext ?_⟩
  change weight (e (e.symm s)) = p.val
  rw [Equiv.apply_symm_apply]
  by_cases h : p.val = m
  · simp [weight, s, h]
  let j : Fin m := ⟨p.val,by omega⟩
  have hf : Finset.univ.filter (fun i => s i = true) = Finset.Iio j := by
    ext i; simp [s, j, Fin.lt_def]
  rw [weight, hf, Fin.card_Iio]

private lemma sphere_nonempty (N : RealNorm (HermMat 𝕜 n)) (hn : 0 < n) :
    (Metric.sphere (0 : WithNorm N) 1).Nonempty := by
  let Y : HermMat 𝕜 n := HermMat.diag (fun _ => 1)
  have hY0 : Y ≠ 0 := by
    intro h0
    have := congrArg (fun M : HermMat 𝕜 n => M.1 ⟨0, hn⟩ ⟨0, hn⟩) h0
    simp [Y] at this
  have hNY : 0 < N Y := N.pos_of_ne_zero hY0
  refine ⟨WithNorm.ofX N ((N Y)⁻¹ • Y), (mem_sphere_ofX_iff N _).mpr ?_⟩
  rw [N.map_smul', abs_of_pos (inv_pos.mpr hNY), inv_mul_cancel₀ hNY.ne']

theorem component_errors (h2 : 2 ≤ m) (hm : m ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    (∀ j ≥ 1, WithNorm.W_norm N (outputs 𝕜 n m) j = WithNorm.W_norm N (sigFamily 𝕜 n m) j) ∧
    WithNorm.W_inf_norm N (outputs 𝕜 n m) = WithNorm.W_inf_norm N (sigFamily 𝕜 n m) := by
  obtain ⟨f,hs,he⟩ := output_signature 𝕜 h2 hm
  obtain ⟨c,-⟩ := hs 0
  let inst : Nonempty (ConnectedComponents (robustLocus (effMap 𝕜 n m))) := ⟨c⟩
  have hn (p : Fin (m+1)) : (WithNorm.ofX N '' sigFamily 𝕜 n m p).Nonempty :=
    ⟨_,0,by simp [sigFamily, sigLocus, posIndex, negIndex, eigDesc_zero],rfl⟩
  apply W_eq_of_mutual_domination _ _ (isCompact_sphere _ _) (sphere_nonempty N (by omega))
  · intro a; rw [he]; exact hn _
  · exact hn
  · intro a; exact ⟨f a, by simp only [closedAttainable, he, Set.Subset.rfl]⟩
  · intro p; obtain ⟨a,rfl⟩ := hs p
    exact ⟨a, by simp only [closedAttainable, he, Set.Subset.rfl]⟩

theorem component_schatten (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n)
    (t : ℝ) (ht : 1 ≤ t) :
    (WithNorm.W_inf_norm (schattenNorm 𝕜 n t ht) (outputs 𝕜 n m)) ^ t =
      1 - (m : ℝ) / (n : ℝ) ∧
    (WithNorm.W_norm (schattenNorm 𝕜 n t ht) (outputs 𝕜 n m) 1) ^ t =
      1 - ((m / 2 : ℕ) : ℝ) / (n : ℝ) := by
  obtain ⟨h,hi⟩ := component_errors h2 hm (schattenNorm 𝕜 n t ht)
  rw [hi, h 1 le_rfl]
  exact ⟨schatten_W_inf_rpow _ ht (by omega) hm, schatten_W_one_rpow _ ht (by omega) hm⟩

theorem component_opNorm (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m < n) :
    WithNorm.W_inf_norm (opNormHerm 𝕜 n) (outputs 𝕜 n m) = 1 ∧
    WithNorm.W_norm (opNormHerm 𝕜 n) (outputs 𝕜 n m) 1 = 1 := by
  obtain ⟨h,hi⟩ := component_errors h2 hm.le (opNormHerm 𝕜 n)
  rw [hi, h 1 le_rfl]; exact opNorm_m_lt_n hm

theorem component_every_norm_gap (hn : 2 ≤ n) (N : RealNorm (HermMat 𝕜 n)) :
    WithNorm.W_inf_norm N (outputs 𝕜 n n) = 0 ∧
    0 < WithNorm.W_norm N (outputs 𝕜 n n) 1 := by
  obtain ⟨h,hi⟩ := component_errors hn le_rfl N
  rw [hi, h 1 le_rfl]; exact every_norm_strict_gap_m_eq_n hn N

/-- A menu of actual components missing a signature has worst error one. -/
theorem component_omission (hn : 2 ≤ n)
    (T : Finset (ConnectedComponents (robustLocus (effMap 𝕜 n n)))) (hT : T.Nonempty)
    (p : Fin (n+1)) (hp : ∀ c ∈ T, outputs 𝕜 n n c ≠ sigFamily 𝕜 n n p) :
    menuErr (fun c => WithNorm.ofX (opNormHerm 𝕜 n) '' outputs 𝕜 n n c)
      (Metric.sphere (0 : WithNorm (opNormHerm 𝕜 n)) 1) T hT = 1 := by
  obtain ⟨f,-,he⟩ := output_signature 𝕜 hn le_rfl
  have hx : p ∉ T.image f := by
    intro h
    obtain ⟨c,hc,hcf⟩ := Finset.mem_image.mp h
    exact hp c hc (by rw [he,hcf])
  conv_rhs => rw [← opNorm_m_eq_n_omitting_signature (𝕜 := 𝕜) (by omega) _ (hT.image f) p hx]
  unfold menuErr menuPointErr strategyErr closedAttainable
  simp only [Finset.inf'_image, Function.comp_def, he]

/-- Any dense refinement confined to component closures needs at least
m+1 labels. No finiteness or nonemptiness is assumed of the index type. -/
theorem dense_refinement_lower_bound (h2 : 2 ≤ m) (hm : m ≤ n) {ι : Type*}
    (S : ι → Set (Fin m → RankOneAtom 𝕜 n))
    (hc : ∀ i, ∃ c, S i ⊆ closure (componentSet (effMap 𝕜 n m) c))
    (hd : closure (⋃ i, effMap 𝕜 n m '' S i) = closure (Set.range (effMap 𝕜 n m))) :
    Nonempty (Fin (m+1) ↪ ι) := by
  choose c h using hc
  obtain ⟨f,-,he⟩ := output_signature 𝕜 h2 hm
  let L := Set.range (f ∘ c)
  have hclosed : IsClosed (⋃ q ∈ L, sigFamily 𝕜 n m q) :=
    (Set.toFinite L).isClosed_biUnion fun q _ => isClosed_sigLocus m q.val
  have hsub : rankLocus 𝕜 n m ⊆ ⋃ q ∈ L, sigFamily 𝕜 n m q := by
    rw [← closure_range_effMap, ← hd]
    apply closure_minimal _ hclosed
    apply Set.iUnion_subset
    intro i Y hY
    refine Set.mem_iUnion₂.mpr ⟨f (c i), ⟨i,rfl⟩, ?_⟩
    rw [← he]
    exact image_closure_subset_closure_image (continuous_effMap m) (Set.image_mono (h i) hY)
  have hs : Function.Surjective (f ∘ c) := by
    intro p
    obtain ⟨Y,hy,hp⟩ := private_signature (𝕜 := 𝕜) p hm
    obtain ⟨q,hq,hY⟩ := Set.mem_iUnion₂.mp (hsub hy)
    rwa [← (hp q).mp hY]
  obtain ⟨g,hg⟩ := hs.hasRightInverse
  exact ⟨⟨g,hg.injective⟩⟩

theorem dense_component_upper_bound (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    ∃ g : Fin (m+1) → ConnectedComponents (robustLocus (effMap 𝕜 n m)),
      closure (⋃ p, effMap 𝕜 n m '' componentSet (effMap 𝕜 n m) (g p)) =
        closure (Set.range (effMap 𝕜 n m)) := by
  obtain ⟨f,hs,he⟩ := output_signature 𝕜 h2 hm
  obtain ⟨g,hg⟩ := hs.hasRightInverse
  refine ⟨g, ?_⟩
  rw [closure_iUnion_of_finite, closure_range_effMap, ← iUnion_sigFamily_eq_rankLocus]
  exact congrArg Set.iUnion (funext fun p => (he (g p)).trans (congrArg _ (hg p)))

end StructureCompetition.RankOneAtom
