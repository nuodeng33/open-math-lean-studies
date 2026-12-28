module

public import StructureCompetition.MatrixPolynomial.CriticalSets

/-! Transport of uncovered points between tolerances with no intervening
critical value. This treats every subfamily at once, without any matrix
word or choice of a minimal cover. -/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

private theorem between_finite_sets {L U : Set ℝ} (hl : L.Finite) (hu : U.Finite)
    (h : ∀ a ∈ L, ∀ b ∈ U, a < b) :
    ∃ y, (∀ a ∈ L, a < y) ∧ (∀ b ∈ U, y < b) := by
  by_cases hL : L.Nonempty
  · obtain ⟨a,ha⟩ := hl.isCompact.exists_isGreatest hL
    by_cases hU : U.Nonempty
    · obtain ⟨b,hb⟩ := hu.isCompact.exists_isLeast hU
      obtain ⟨y,hl',hu'⟩ := exists_between (h a ha.1 b hb.1)
      exact ⟨y,fun _ hv => (ha.2 hv).trans_lt hl',fun _ hv => hu'.trans_le (hb.2 hv)⟩
    · obtain ⟨y,hy⟩ := exists_gt a
      exact ⟨y,fun _ hv => (ha.2 hv).trans_lt hy,fun b hb => (hU ⟨b,hb⟩).elim⟩
  · obtain ⟨b,hb⟩ := hu.bddBelow
    obtain ⟨y,hy⟩ := exists_lt b
    exact ⟨y,fun a ha => (hL ⟨a,ha⟩).elim,fun _ hv => hy.trans_le (hb hv)⟩

variable {P : OddPosLeadPoly} {x y R t δ : ℝ}

/-- For t ≤ δ, finite upper endpoints still strictly below x at t
impose lower bounds on the transported point at δ. -/
private noncomputable def lowerConstraints (P : OddPosLeadPoly) (t δ x : ℝ) : Set ℝ :=
  (fun i => criticalValues P i + δ) '' {i | criticalValues P i + t < x}

/-- Finite lower endpoints strictly above x impose upper bounds. -/
private noncomputable def upperConstraints (P : OddPosLeadPoly) (t δ x : ℝ) : Set ℝ :=
  (fun i => criticalValues P i - δ) '' {i | x < criticalValues P i - t}

private lemma lowerConstraints_finite (P : OddPosLeadPoly) (t δ x : ℝ) :
    (lowerConstraints P t δ x).Finite := (Set.toFinite _).image _

private lemma upperConstraints_finite (P : OddPosLeadPoly) (t δ x : ℝ) :
    (upperConstraints P t δ x).Finite := (Set.toFinite _).image _

/-- A lower and an upper bound can meet only at a half-gap. -/
private lemma constraints_separated (ht : 0 ≤ t)
    (h : ∀ c ∈ criticalHalfGaps P, c ≤ δ → c ≤ t) :
    ∀ a ∈ lowerConstraints P t δ x, ∀ b ∈ upperConstraints P t δ x, a < b := by
  rintro _ ⟨i,hi,rfl⟩ _ ⟨j,hj,rfl⟩
  change criticalValues P i + t < x at hi
  change x < criticalValues P j - t at hj
  have hmem : |criticalValues P j - criticalValues P i| / 2 ∈ criticalHalfGaps P :=
    Or.inr ⟨(j,i),rfl⟩
  have hc := h _ hmem
  rw [abs_of_pos (by linarith : 0 < criticalValues P j - criticalValues P i)] at hc
  by_contra! he
  have := hc (by linarith)
  linarith

/-- Membership at y in any δ-band forces membership at x in its t-band.
Unbounded and zero-extremum branches are included by branchBand. -/
private lemma transfer_membership (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (hl : ∀ a ∈ lowerConstraints P t δ x, a < y)
    (hu : ∀ b ∈ upperConstraints P t δ x, y < b) (k : Fin (P.numExtr+1)) :
    y ∈ (enlargedRanges P δ hδ k).toSet → x ∈ (enlargedRanges P t ht k).toSet := by
  have hlo (i) (hi : criticalValues P i ≤ y + δ) : criticalValues P i ≤ x + t := by
    by_contra! he
    have := hu _ ⟨i,show x < criticalValues P i - t by linarith,rfl⟩
    linarith
  have hhi (i) (hi : y - δ ≤ criticalValues P i) : x - t ≤ criticalValues P i := by
    by_contra! he
    have := hl _ ⟨i,show criticalValues P i + t < x by linarith,rfl⟩
    linarith
  rw [← branchBand_iff, ← branchBand_iff]
  unfold branchBand
  split_ifs
  · exact hhi _
  · exact id
  · exact fun h => ⟨h.1.imp (hlo _) (hlo _),h.2.imp (hhi _) (hhi _)⟩
  · exact hlo _

theorem critical_transfer_univ (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (h : ∀ c ∈ criticalHalfGaps P, c ≤ δ → c ≤ t) (x : ℝ) :
    ∃ y : ℝ, ∀ k, y ∈ (enlargedRanges P δ hδ k).toSet →
      x ∈ (enlargedRanges P t ht k).toSet := by
  obtain ⟨y,hl,hu⟩ := between_finite_sets (lowerConstraints_finite P t δ x)
    (upperConstraints_finite P t δ x) (constraints_separated ht h)
  exact ⟨y,transfer_membership ht hδ hl hu⟩

/-- On the bounded test, collisions with the two ends add exactly the
endpoint-distance possibilities. The transferred point can be chosen
in the open interval even when the original point was an endpoint. -/
theorem critical_transfer_Icc (hR : 0 < R) (ht : 0 ≤ t) (hδ : 0 ≤ δ)
    (h : ∀ c ∈ criticalTolerances P R, c ≤ δ → c ≤ t) (hx : x ∈ Set.Icc (-R) R) :
    ∃ y ∈ Set.Ioo (-R) R, ∀ k, y ∈ (enlargedRanges P δ hδ k).toSet →
      x ∈ (enlargedRanges P t ht k).toSet := by
  have hsep : ∀ a ∈ insert (-R) (lowerConstraints P t δ x),
      ∀ b ∈ insert R (upperConstraints P t δ x), a < b := by
    rintro a (ha | ha) b (hb | hb)
    · rw [ha,hb]
      linarith
    · rw [ha]
      obtain ⟨i,hi,rfl⟩ := hb
      change x < criticalValues P i - t at hi
      have hc := h _ (Or.inl (Or.inr (Set.mem_range_self i)))
      change |criticalValues P i - (-R)| ≤ δ → |criticalValues P i - (-R)| ≤ t at hc
      rw [abs_of_pos (by linarith [hx.1] : 0 < criticalValues P i - (-R))] at hc
      by_contra! he
      have := hc (by linarith)
      linarith [hx.1]
    · rw [hb]
      obtain ⟨i,hi,rfl⟩ := ha
      change criticalValues P i + t < x at hi
      have hc := h _ (Or.inr (Set.mem_range_self i))
      change |R - criticalValues P i| ≤ δ → |R - criticalValues P i| ≤ t at hc
      rw [abs_of_pos (by linarith [hx.2] : 0 < R - criticalValues P i)] at hc
      by_contra! he
      have := hc (by linarith)
      linarith [hx.2]
    · exact constraints_separated ht (fun c hc => h c (criticalHalfGaps_subset _ _ hc)) a ha b hb
  obtain ⟨y,hl,hu⟩ := between_finite_sets ((lowerConstraints_finite P t δ x).insert (-R))
    ((upperConstraints_finite P t δ x).insert R) hsep
  refine ⟨y,⟨hl _ (Set.mem_insert _ _),hu _ (Set.mem_insert _ _)⟩,?_⟩
  exact transfer_membership ht hδ (fun _ ha => hl _ (Or.inr ha)) (fun _ hb => hu _ (Or.inr hb))

end StructureCompetition.MatrixPolynomial
