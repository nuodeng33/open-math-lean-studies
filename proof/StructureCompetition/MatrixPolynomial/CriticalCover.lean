module

public import StructureCompetition.MatrixPolynomial.CriticalTransfer

/-! A tolerance may be rounded down to the last candidate without changing
a single covering subfamily. In particular the exact scalar cover number
is constant until the next candidate is reached. -/

@[expose] public section

open scoped ENNReal

namespace StructureCompetition.MatrixPolynomial

variable {P : OddPosLeadPoly} {t δ R : ℝ}

theorem enlargedRanges_mono_tolerance (P : OddPosLeadPoly) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hle : t ≤ δ) (k : Fin (P.numExtr+1)) :
    (enlargedRanges P t ht k).toSet ⊆ (enlargedRanges P δ hδ k).toSet := by
  intro x hx
  rw [enlargedRanges, ClosedInterval.mem_enlarge_iff] at hx ⊢
  exact ⟨hx.1.trans (EReal.coe_le_coe_iff.mpr (by linarith)),
    (EReal.coe_le_coe_iff.mpr (by linarith)).trans hx.2⟩

private theorem same_cover_of_transfer (ht : 0 ≤ t) (hδ : 0 ≤ δ) (hle : t ≤ δ)
    {K : Set ℝ}
    (h : ∀ x ∈ K, ∃ y ∈ K, ∀ k, y ∈ (enlargedRanges P δ hδ k).toSet →
      x ∈ (enlargedRanges P t ht k).toSet)
    (T : Finset (Fin (P.numExtr+1))) :
    IsIntervalCover (enlargedRanges P t ht) K T ↔
      IsIntervalCover (enlargedRanges P δ hδ) K T := by
  constructor
  · intro hc x hx
    obtain ⟨k,hk,hm⟩ := Set.mem_iUnion₂.mp (hc hx)
    exact Set.mem_iUnion₂.mpr ⟨k,hk,enlargedRanges_mono_tolerance P ht hδ hle k hm⟩
  · intro hc x hx
    obtain ⟨y,hy,he⟩ := h x hx
    obtain ⟨k,hk,hm⟩ := Set.mem_iUnion₂.mp (hc hy)
    exact Set.mem_iUnion₂.mpr ⟨k,hk,he k hm⟩

theorem critical_cover_univ_iff (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hc : IsGreatest (criticalHalfGaps P ∩ Set.Iic δ) t)
    (T : Finset (Fin (P.numExtr+1))) :
    IsIntervalCover (enlargedRanges P t ht) Set.univ T ↔
      IsIntervalCover (enlargedRanges P δ hδ) Set.univ T := by
  refine same_cover_of_transfer ht hδ hc.1.2 ?_ T
  intro x _
  obtain ⟨y,hy⟩ := critical_transfer_univ ht hδ (P := P) (fun _ h he => hc.2 ⟨h,he⟩) x
  exact ⟨y,Set.mem_univ _,hy⟩

theorem critical_cover_Icc_iff (hR : 0 < R) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hc : IsGreatest (criticalTolerances P R ∩ Set.Iic δ) t)
    (T : Finset (Fin (P.numExtr+1))) :
    IsIntervalCover (enlargedRanges P t ht) (Set.Icc (-R) R) T ↔
      IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) T := by
  refine same_cover_of_transfer ht hδ hc.1.2 ?_ T
  intro x hx
  obtain ⟨y,hy,he⟩ := critical_transfer_Icc hR ht hδ (P := P)
    (fun _ h he => hc.2 ⟨h,he⟩) hx
  exact ⟨y,Set.Ioo_subset_Icc_self hy,he⟩

private lemma same_count_of_same_covers {ι : Type*} [Fintype ι]
    {F G : ι → ClosedInterval} {K : Set ℝ}
    (h : ∀ T, IsIntervalCover F K T ↔ IsIntervalCover G K T) :
    minCoverCount F K = minCoverCount G K := by
  unfold minCoverCount
  congr 1
  ext n
  simp only [Set.mem_ofPred_eq,h]

theorem critical_count_univ (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hc : IsGreatest (criticalHalfGaps P ∩ Set.Iic δ) t) :
    minCoverCount (enlargedRanges P t ht) Set.univ =
      minCoverCount (enlargedRanges P δ hδ) Set.univ :=
  same_count_of_same_covers (critical_cover_univ_iff ht hδ hc)

theorem critical_count_ball (hR : 0 < R) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hc : IsGreatest (criticalTolerances P R ∩ Set.Iic δ) t) :
    tauBall P R t ht = tauBall P R δ hδ :=
  same_count_of_same_covers (critical_cover_Icc_iff hR ht hδ hc)

/-- There is no need to identify an extremum list or prescribe a scalar cover. -/
theorem critical_reduction_ball (P : OddPosLeadPoly) (hR : 0 < R) (hδ : 0 ≤ δ) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t, IsGreatest (criticalTolerances P R ∩ Set.Iic δ) t ∧
      tauBall P R t ht = tauBall P R δ hδ ∧
      ∀ T, IsIntervalCover (enlargedRanges P t ht) (Set.Icc (-R) R) T ↔
        IsIntervalCover (enlargedRanges P δ hδ) (Set.Icc (-R) R) T := by
  obtain ⟨t,ht,hc⟩ := exists_critical_floor (finite_criticalTolerances P R)
    (zero_mem_criticalTolerances P R) hδ
  exact ⟨t,ht,hc,critical_count_ball hR ht hδ hc,critical_cover_Icc_iff hR ht hδ hc⟩

theorem critical_reduction_univ (P : OddPosLeadPoly) (hδ : 0 ≤ δ) :
    ∃ t : ℝ, ∃ ht : 0 ≤ t, IsGreatest (criticalHalfGaps P ∩ Set.Iic δ) t ∧
      minCoverCount (enlargedRanges P t ht) Set.univ =
        minCoverCount (enlargedRanges P δ hδ) Set.univ ∧
      ∀ T, IsIntervalCover (enlargedRanges P t ht) Set.univ T ↔
        IsIntervalCover (enlargedRanges P δ hδ) Set.univ T := by
  obtain ⟨t,ht,hc⟩ := exists_critical_floor (finite_criticalHalfGaps P)
    (zero_mem_criticalHalfGaps P) hδ
  exact ⟨t,ht,hc,critical_count_univ ht hδ hc,critical_cover_univ_iff ht hδ hc⟩

/-- If a predicate depends only on the cover number then its least
admissible nonnegative tolerance is a candidate. -/
theorem critical_least_univ (P : OddPosLeadPoly) (A : ℕ → Prop) {d : ℝ}
    (hd : IsLeast {δ : ℝ | ∃ hδ : 0 ≤ δ, A (minCoverCount (enlargedRanges P δ hδ) Set.univ)} d) :
    d ∈ criticalHalfGaps P := by
  obtain ⟨hδ,ha⟩ := hd.1
  obtain ⟨t,ht,hc,he,-⟩ := critical_reduction_univ P hδ
  have hdt : d ≤ t := hd.2 ⟨ht,he.symm ▸ ha⟩
  exact (le_antisymm hc.1.2 hdt) ▸ hc.1.1

/-- The full-space error may be infinite. Every finite error satisfying
the full-line threshold formula is one of the scalar half-gaps. -/
theorem critical_error_univ (P : OddPosLeadPoly) (A : ℕ → Prop) (E : ℝ≥0∞)
    (h : ∀ δ : ℝ, ∀ hδ : 0 ≤ δ, E ≤ ENNReal.ofReal δ ↔
      A (minCoverCount (enlargedRanges P δ hδ) Set.univ)) :
    E = ∞ ∨ E.toReal ∈ criticalHalfGaps P := by
  by_cases he : E = ∞
  · exact Or.inl he
  right
  apply critical_least_univ P A
  constructor
  · exact ⟨ENNReal.toReal_nonneg,(h _ _).mp (ENNReal.ofReal_toReal he).ge⟩
  · rintro δ ⟨hδ,ha⟩
    exact (ENNReal.le_ofReal_iff_toReal_le he hδ).mp ((h δ hδ).mpr ha)

end StructureCompetition.MatrixPolynomial
