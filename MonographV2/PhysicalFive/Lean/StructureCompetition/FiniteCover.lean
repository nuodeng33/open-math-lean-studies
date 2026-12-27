module

public import StructureCompetition.MenuError

/-!
# Finite-Family Covering, Private Targets, and Inclusion-Maximal Reduction

Formalizes the finite-family characterizations of §1 of `StructureCompetition/INTRINSIC.md`:
- Attainment of `W_j` by a finite menu.
- `W_j ≤ t` iff closed `t`-neighborhoods of at most `j` members cover `K`.
- `W_∞ = 0 < W_1` iff `K ⊆ L` and no closed member `B_h` contains `K`.
- Private-target characterization of indispensable strategies.
- Reduction to inclusion-maximal distinct `B_h`.
-/

@[expose] public section

namespace StructureCompetition

variable {X : Type*} [PseudoMetricSpace X] {ι : Type*}

/-- For a finite family, `W_j` is attained by some menu of size `≤ j`. -/
theorem exists_attaining_menu [Finite ι] [Nonempty ι] (S : ι → Set X) (K : Set X)
    {j : ℕ} (hj : 1 ≤ j) :
    ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ menuErr S K T hT = W S K j := by
  let E : Set ℝ := { r : ℝ | ∃ (T : Finset ι) (hT : T.Nonempty), T.card ≤ j ∧ r = menuErr S K T hT }
  have hfin : E.Finite := by
    have := Fintype.ofFinite ι
    refine Set.Finite.subset (s := (fun T : Finset ι =>
      if hT : T.Nonempty then menuErr S K T hT else 0) '' Set.univ)
      (Set.finite_univ.image _) ?_
    rintro r ⟨T, hT, -, rfl⟩
    exact ⟨T, Set.mem_univ T, by simp [hT]⟩
  have hne : E.Nonempty := W_set_nonempty S K hj
  have hfin_ne : hfin.toFinset.Nonempty := by
    obtain ⟨r, hr⟩ := hne
    exact ⟨r, hfin.mem_toFinset.mpr hr⟩
  let m : ℝ := hfin.toFinset.min' hfin_ne
  have hm_mem : m ∈ E := hfin.mem_toFinset.mp (Finset.min'_mem hfin.toFinset hfin_ne)
  have hm_le : ∀ r ∈ E, m ≤ r := fun r hr =>
    Finset.min'_le hfin.toFinset r (hfin.mem_toFinset.mpr hr)
  have hm_eq : W S K j = m := le_antisymm (csInf_le ⟨m, hm_le⟩ hm_mem) (le_csInf hne hm_le)
  obtain ⟨T, hT, hcard, hEq⟩ := hm_mem
  exact ⟨T, hT, hcard, by rw [← hEq, hm_eq]⟩

/-- For a finite family, `W_j ≤ t` iff the closed `t`-neighborhoods
`{x | dist(x, B_h) ≤ t}` of at most `j` members cover `K`. -/
theorem W_le_iff_closed_nbhd_cover [Finite ι] [Nonempty ι] (S : ι → Set X) {K : Set X}
    (hK : IsCompact K) (hKne : K.Nonempty) {j : ℕ} (hj : 1 ≤ j) (t : ℝ) :
    W S K j ≤ t ↔
      ∃ (T : Finset ι), T.Nonempty ∧ T.card ≤ j ∧
        K ⊆ ⋃ h ∈ T, { x : X | strategyErr S h x ≤ t } := by
  constructor
  · intro hW
    obtain ⟨T, hT, hcard, hEq⟩ := exists_attaining_menu S K hj
    refine ⟨T, hT, hcard, fun x hxK => ?_⟩
    have hle : menuPointErr S T hT x ≤ t :=
      (menuPointErr_le_menuErr S hK T hT hxK).trans (hEq.le.trans hW)
    obtain ⟨h, hhT, hmin⟩ := Finset.exists_mem_eq_inf' hT (fun h => strategyErr S h x)
    have hmin' : menuPointErr S T hT x = strategyErr S h x := hmin
    exact Set.mem_iUnion₂.mpr ⟨h, hhT, by show strategyErr S h x ≤ t; linarith⟩
  · rintro ⟨T, hT, hcard, hcov⟩
    refine (W_le_menuErr S hK hKne T hT hcard).trans ?_
    rw [menuErr_le_iff S hKne T hT t hK]
    intro x hxK
    obtain ⟨h, hhT, hle⟩ := Set.mem_iUnion₂.mp (hcov hxK)
    exact (Finset.inf'_le (f := fun h => strategyErr S h x) hhT).trans hle

/-- In a metric space, `W_∞ = 0 < W_1` iff `K ⊆ L` and no closed member `B_h` contains `K`. -/
theorem W_inf_eq_zero_and_W_one_pos_iff {X : Type*} [MetricSpace X] [Finite ι] [Nonempty ι]
    (S : ι → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hS : ∀ h, (S h).Nonempty) :
    (W_inf S K = 0 ∧ 0 < W S K 1) ↔
      (K ⊆ globalClosure S ∧ ∀ h : ι, ¬ K ⊆ closedAttainable S h) := by
  have hL_ne : (globalClosure S).Nonempty := by
    obtain ⟨h₀⟩ := ‹Nonempty ι›
    obtain ⟨y, hy⟩ := hS h₀
    exact ⟨y, subset_closure (Set.mem_iUnion.mpr ⟨h₀, hy⟩)⟩
  have hB_ne : ∀ h, (closedAttainable S h).Nonempty :=
    fun h => (hS h).mono subset_closure
  have hWinf0 : W_inf S K = 0 ↔ K ⊆ globalClosure S := by
    constructor
    · intro h0 x hxK
      have hle : Metric.infDist x (globalClosure S) ≤ 0 :=
        h0 ▸ le_csSup (hK.image (continuous_infDist_globalClosure S)).bddAbove ⟨x, hxK, rfl⟩
      have heq0 : Metric.infDist x (globalClosure S) = 0 := le_antisymm hle Metric.infDist_nonneg
      exact (isClosed_closure.mem_iff_infDist_zero hL_ne).mpr heq0
    · intro hsub
      apply le_antisymm _ (W_inf_nonneg S hK hKne)
      apply csSup_le (hKne.image _)
      rintro _ ⟨x, hxK, rfl⟩
      dsimp only
      rw [Metric.infDist_zero_of_mem (hsub hxK)]
  have hW1pos : 0 < W S K 1 ↔ ∀ h : ι, ¬ K ⊆ closedAttainable S h := by
    rw [← not_le]
    rw [W_le_iff_closed_nbhd_cover S hK hKne le_rfl 0]
    constructor
    · intro hnot h hsub
      apply hnot
      refine ⟨{h}, Finset.singleton_nonempty h, by simp, fun x hxK => ?_⟩
      refine Set.mem_iUnion₂.mpr ⟨h, Finset.mem_singleton_self h, ?_⟩
      change Metric.infDist x (closedAttainable S h) ≤ 0
      rw [Metric.infDist_zero_of_mem (hsub hxK)]
    · rintro hnot ⟨T, hT, hcard, hcov⟩
      have hcard1 : T.card = 1 := le_antisymm hcard (Finset.card_pos.mpr hT)
      obtain ⟨h, rfl⟩ := Finset.card_eq_one.mp hcard1
      apply hnot h
      intro x hxK
      obtain ⟨h', hh', hle⟩ := Set.mem_iUnion₂.mp (hcov hxK)
      rw [Finset.mem_singleton.mp hh'] at hle
      have heq0 : Metric.infDist x (closedAttainable S h) = 0 :=
        le_antisymm hle Metric.infDist_nonneg
      exact (isClosed_closure.mem_iff_infDist_zero (hB_ne h)).mpr heq0
  exact and_congr hWinf0 hW1pos

/-- Deleting member `h` breaks an exact cover in closure iff `h` has a private target,
and any private target has a relatively open neighborhood in `K` missed by all other `B_{h'}`. -/
theorem private_target_characterization [Finite ι] (S : ι → Set X) {K : Set X}
    (hcov : K ⊆ ⋃ h', closedAttainable S h') (h : ι) :
    (¬ K ⊆ ⋃ (h' : ι) (_ : h' ≠ h), closedAttainable S h') ↔
      ∃ x ∈ K, x ∈ closedAttainable S h ∧
        (∀ h' ≠ h, x ∉ closedAttainable S h') ∧
        ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ ∀ h' ≠ h, Disjoint (K ∩ U) (closedAttainable S h') := by
  constructor
  · intro hnot
    rw [Set.not_subset] at hnot
    obtain ⟨x, hxK, hxnot⟩ := hnot
    have hxothers : ∀ h' ≠ h, x ∉ closedAttainable S h' := by
      intro h' hne hmem
      exact hxnot (Set.mem_iUnion₂.mpr ⟨h', hne, hmem⟩)
    obtain ⟨h₀, hxh₀⟩ := Set.mem_iUnion.mp (hcov hxK)
    have hh₀ : h₀ = h := by
      by_contra hne
      exact hxothers h₀ hne hxh₀
    subst hh₀
    have hclosed : IsClosed (⋃ (h' : ι) (_ : h' ≠ h₀), closedAttainable S h') := by
      refine Set.Finite.isClosed_biUnion (Set.toFinite {h' : ι | h' ≠ h₀}) ?_
      intro h' _
      exact isClosed_closure
    refine ⟨x, hxK, hxh₀, hxothers, (⋃ (h' : ι) (_ : h' ≠ h₀), closedAttainable S h')ᶜ,
      hclosed.isOpen_compl, hxnot, ?_⟩
    intro h' hne
    rw [Set.disjoint_left]
    intro y ⟨_, hyU⟩ hyB
    exact hyU (Set.mem_iUnion₂.mpr ⟨h', hne, hyB⟩)
  · rintro ⟨x, hxK, -, hxothers, -⟩ hsub
    obtain ⟨h', hne, hmem⟩ := Set.mem_iUnion₂.mp (hsub hxK)
    exact hxothers h' hne hmem

lemma W_le_of_domination {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (A : ι₁ → Set X) (B : ι₂ → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hA : ∀ a, (A a).Nonempty)
    (hAB : ∀ a : ι₁, ∃ b : ι₂, closedAttainable A a ⊆ closedAttainable B b)
    {j : ℕ} (hj : 1 ≤ j) :
    W B K j ≤ W A K j := by
  apply le_csInf (W_set_nonempty A K hj)
  rintro r ⟨T, hT, hcard, rfl⟩
  classical
  choose g hg using hAB
  let T' : Finset ι₂ := T.image g
  have hT' : T'.Nonempty := hT.image g
  have hcard' : T'.card ≤ j := Finset.card_image_le.trans hcard
  refine (W_le_menuErr B hK hKne T' hT' hcard').trans ?_
  rw [menuErr_le_iff B hKne T' hT' _ hK]
  intro x hxK
  obtain ⟨a, haT, haeq⟩ := Finset.exists_mem_eq_inf' hT (fun a => strategyErr A a x)
  have h1 : menuPointErr B T' hT' x ≤ strategyErr B (g a) x :=
    Finset.inf'_le (f := fun b => strategyErr B b x) (Finset.mem_image_of_mem g haT)
  have h2 : strategyErr B (g a) x ≤ strategyErr A a x :=
    Metric.infDist_le_infDist_of_subset (hg a) ((hA a).mono subset_closure)
  have h3 : strategyErr A a x ≤ menuErr A K T hT := by
    have : menuPointErr A T hT x = strategyErr A a x := haeq
    rw [← this]
    exact menuPointErr_le_menuErr A hK T hT hxK
  exact h1.trans (h2.trans h3)

/-- Reduction to inclusion-maximal closed outputs: if every `B_h` is contained in some
`B'_{h'}` and vice versa, then all `W_j` and `W_∞` agree. -/
theorem W_eq_of_mutual_domination {ι₁ ι₂ : Type*} [Nonempty ι₁] [Nonempty ι₂]
    (S₁ : ι₁ → Set X) (S₂ : ι₂ → Set X) {K : Set X} (hK : IsCompact K) (hKne : K.Nonempty)
    (hS₁ : ∀ h, (S₁ h).Nonempty) (hS₂ : ∀ h, (S₂ h).Nonempty)
    (h12 : ∀ h₁ : ι₁, ∃ h₂ : ι₂, closedAttainable S₁ h₁ ⊆ closedAttainable S₂ h₂)
    (h21 : ∀ h₂ : ι₂, ∃ h₁ : ι₁, closedAttainable S₂ h₂ ⊆ closedAttainable S₁ h₁) :
    (∀ j ≥ 1, W S₁ K j = W S₂ K j) ∧ W_inf S₁ K = W_inf S₂ K := by
  have hL : globalClosure S₁ = globalClosure S₂ := by
    apply le_antisymm
    · unfold globalClosure
      apply closure_minimal _ isClosed_closure
      intro x hx
      obtain ⟨h₁, hxh₁⟩ := Set.mem_iUnion.mp hx
      obtain ⟨h₂, hsub⟩ := h12 h₁
      have : closedAttainable S₂ h₂ ⊆ closure (⋃ h, S₂ h) :=
        closure_mono (Set.subset_iUnion S₂ h₂)
      exact this (hsub (subset_closure hxh₁))
    · unfold globalClosure
      apply closure_minimal _ isClosed_closure
      intro x hx
      obtain ⟨h₂, hxh₂⟩ := Set.mem_iUnion.mp hx
      obtain ⟨h₁, hsub⟩ := h21 h₂
      have : closedAttainable S₁ h₁ ⊆ closure (⋃ h, S₁ h) :=
        closure_mono (Set.subset_iUnion S₁ h₁)
      exact this (hsub (subset_closure hxh₂))
  refine ⟨fun j hj => le_antisymm
    (W_le_of_domination S₂ S₁ hK hKne hS₂ h21 hj)
    (W_le_of_domination S₁ S₂ hK hKne hS₁ h12 hj), ?_⟩
  unfold W_inf
  rw [hL]

/-- For a finite family, every `B_h` is contained in an inclusion-maximal `B_{h'}`,
so restricting to inclusion-maximal members preserves every `W_j` and `W_∞`. -/
theorem exists_maximal_closedAttainable [Finite ι] (S : ι → Set X) (h : ι) :
    ∃ h' : ι, closedAttainable S h ⊆ closedAttainable S h' ∧
      ∀ k : ι, closedAttainable S h' ⊆ closedAttainable S k →
        closedAttainable S k = closedAttainable S h' := by
  let F : Set (Set X) := { A | ∃ k : ι, closedAttainable S h ⊆ A ∧ A = closedAttainable S k }
  have hF_fin : F.Finite := by
    refine Set.Finite.subset (s := Set.range (closedAttainable S)) (Set.finite_range _) ?_
    rintro A ⟨k, -, rfl⟩
    exact ⟨k, rfl⟩
  have hF_ne : F.Nonempty := ⟨closedAttainable S h, h, Set.Subset.rfl, rfl⟩
  obtain ⟨M, ⟨h', hsub, rfl⟩, hmax⟩ := hF_fin.exists_maximal hF_ne
  refine ⟨h', hsub, fun k hk => ?_⟩
  have hkmem : closedAttainable S k ∈ F := ⟨k, hsub.trans hk, rfl⟩
  exact le_antisymm (hmax hkmem hk) hk

end StructureCompetition
