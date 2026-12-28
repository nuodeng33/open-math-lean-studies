module

public import StructureCompetition.Spacing.Sequence

/-!
# Two ways to check confinement of long gaps

All boundedness hypotheses are upper bounds. This is equivalent to
ordinary boundedness for nonnegative costs. The first form is about
menus, the second about individual edges and their endpoint flags.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

variable {P : Problem}

/-- Condition 1, including the bounded comparison sequence. -/
def BoundedMenus (P : Problem) : Prop :=
  (∃ M : ℕ → Menu, ∃ C : ℝ, ∀ᶠ N in atTop, P.Valid N (M N) ∧ P.value N (M N) ≤ C) ∧
  ∀ M : ℕ → Menu, (∃ C : ℝ, ∀ᶠ N in atTop, P.Valid N (M N) ∧ P.value N (M N) ≤ C) →
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ i ≤ (M N).r,
      (P.k N:ℝ) * ((M N).node (i+1) - (M N).node i) ≤ B

/-- Selecting a maximum scaled gap on each sublevel set turns the
sequence hypothesis into a uniform estimate for all its menus. -/
theorem BoundedMenus.confined (hb : BoundedMenus P) : Confined P := by
  obtain ⟨A, C, ha⟩ := hb.1
  intro c
  let Q : Problem := {P with cost := fun N _ x y => (P.k N:ℝ) * (y-x)}
  have hsel (N : ℕ) : ∃ m : Menu,
      (P.Valid N (A N) ∧ P.value N (A N) ≤ C →
        P.Valid N m ∧ P.value N m ≤ max C c) ∧
      ∀ M, P.Valid N M → P.value N M ≤ c → Q.value N M ≤ Q.value N m := by
    let S : Set ℝ := {s | ∃ M, P.Valid N M ∧ P.value N M ≤ c ∧ Q.value N M = s}
    have hs : S.Finite := (Q.values_finite N).subset (by
      rintro _ ⟨M, hv, _, rfl⟩
      exact ⟨M, hv, rfl⟩)
    by_cases h : S.Nonempty
    · obtain ⟨m, hm, hl, he⟩ := hs.isCompact.sSup_mem h
      exact ⟨m, fun _ => ⟨hm, hl.trans (le_max_right _ _)⟩,
        fun M hM hc => (le_csSup hs.bddAbove (show Q.value N M ∈ S from ⟨M, hM, hc, rfl⟩)).trans_eq he.symm⟩
    · refine ⟨A N, fun h' => ⟨h'.1, h'.2.trans (le_max_left _ _)⟩, ?_⟩
      exact fun M hM hc => (h ⟨_, M, hM, hc, rfl⟩).elim
  choose M hM hdom using hsel
  obtain ⟨B, he⟩ := hb.2 M ⟨max C c, ha.mono fun N hN => hM N hN⟩
  refine ⟨max B 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [he] with N hN m hm hc i hi
  have hle : Q.value N (M N) ≤ B := (Q.value_le_iff N (M N) B).mpr hN
  exact ((Q.edgeCost_le N m hi).trans ((hdom N m hm hc).trans hle)).trans (le_max_left _ _)

theorem Assumptions.boundedMenus {c₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (h : Assumptions P c₀ G) : BoundedMenus P := by
  constructor
  · obtain ⟨M, hm⟩ := h.optimal_sequence
    obtain ⟨c, hs, -⟩ := h.exists_unique_level
    refine ⟨M, c+1, ?_⟩
    filter_upwards [hm, h.upper hs (show c < c+1 by linarith)] with N hM hl
    exact ⟨hM.1, hM.2.trans_le hl.le⟩
  · rintro M ⟨C, hc⟩
    obtain ⟨B, _, hb⟩ := h.confined C
    exact ⟨B, (hc.and hb).mono fun _ hN => hN.2 _ hN.1.1 hN.1.2⟩

/-- Practical edge criterion for spectral applications. -/
def LongGapLaw (P : Problem) : Prop :=
  ∀ (s : Role) (φ : ℕ → ℕ), StrictMono φ → ∀ x y : ℕ → ℝ,
    (∀ i, P.Edge (φ i) s (x i) (y i) ∧ x i < y i) →
    Tendsto (fun i => (P.k (φ i):ℝ) * (y i - x i)) atTop atTop →
    Tendsto (fun i => P.cost (φ i) s (x i) (y i)) atTop atTop

private lemma bounded_role (hl : LongGapLaw P) (s : Role) (c : ℝ) :
    ∃ B : ℝ, ∀ᶠ N in atTop, ∀ x y, P.Edge N s x y → P.cost N s x y ≤ c →
      (P.k N:ℝ) * (y-x) ≤ B := by
  by_contra h
  have bad (i : ℕ) : ∃ N ≥ i, ∃ x y, P.Edge N s x y ∧ P.cost N s x y ≤ c ∧
      (i:ℝ) < (P.k N:ℝ) * (y-x) := by
    by_contra hn
    apply h
    refine ⟨i, eventually_atTop.mpr ⟨i, fun N hi x y he hc => ?_⟩⟩
    exact not_lt.mp fun h' => hn ⟨N, hi, x, y, he, hc, h'⟩
  choose φ hφ x y hE hcost hlen using bad
  obtain ⟨ψ, hψ, hs⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hφ tendsto_id)
  have hxy (i : ℕ) : x i < y i := by
    by_contra! hh
    exact (show (0:ℝ) ≤ i from Nat.cast_nonneg _).not_gt
      ((hlen i).trans_le (mul_nonpos_of_nonneg_of_nonpos (Nat.cast_nonneg _) (sub_nonpos.mpr hh)))
  have ht : Tendsto (fun i => (P.k (φ i):ℝ) * (y i - x i)) atTop atTop :=
    tendsto_atTop_mono (fun i => (hlen i).le) tendsto_natCast_atTop_atTop
  have hlim := hl s (φ ∘ ψ) hs (x ∘ ψ) (y ∘ ψ) (fun i => ⟨hE (ψ i), hxy (ψ i)⟩)
    (ht.comp hψ.tendsto_atTop)
  obtain ⟨i, hi⟩ := (hlim.eventually_gt_atTop c).exists
  exact hi.not_ge (hcost (ψ i))

theorem LongGapLaw.confined (hl : LongGapLaw P) : Confined P := by
  intro c
  choose B hB using fun s => bounded_role hl s c
  obtain ⟨b, hb⟩ := (Set.finite_range B).bddAbove
  refine ⟨max b 1, lt_of_lt_of_le zero_lt_one (le_max_right _ _), ?_⟩
  filter_upwards [eventually_all.mpr hB] with N hN m hm hc i hi
  exact (hN _ _ _ (P.edge_of_valid N m hm hi) ((P.edgeCost_le N m hi).trans hc)).trans
    ((hb (Set.mem_range_self _)).trans (le_max_left _ _))

theorem Assumptions.of_edge_limits {c₀ : ℝ} {G L : ℝ → ℝ → ℝ}
    (hf : Fine P) (hg : Family c₀ G) (hl : SequentialLaw P L) (hbig : LongGapLaw P)
    (ht : ∀ c > c₀, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ≥ 0,
      (L v u ≤ c ↔ v ≤ G c u) ∧ (L v u < c ↔ v < G c u)) :
    Assumptions P c₀ G :=
  Assumptions.of_sequential hf hbig.confined hg hl ht

end StructureCompetition.Spacing
