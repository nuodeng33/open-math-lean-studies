module

public import StructureCompetition.Spacing.Main

/-!
# The sufficient sequential criterion for SPACING

Each endpoint flag can be checked separately, along arbitrary
subsequences of problem sizes. Continuity of the putative limiting
edge cost is unnecessary for this implication.
-/

@[expose] public section

namespace StructureCompetition.Spacing

open Filter Topology Set MeasureTheory

/-- The arguments of L are the limiting scaled length and left endpoint.
Separate tests for the finitely many endpoint flags suffice. -/
def SequentialLaw (P : Problem) (L : ℝ → ℝ → ℝ) : Prop :=
  ∀ (s : Role) (φ : ℕ → ℕ), StrictMono φ → ∀ x y : ℕ → ℝ,
    (∀ i, P.Edge (φ i) s (x i) (y i) ∧ x i < y i) →
      ∀ u v : ℝ, Tendsto x atTop (𝓝 u) →
        Tendsto (fun i => (P.k (φ i) : ℝ) * (y i - x i)) atTop (𝓝 v) →
        Tendsto (fun i => P.cost (φ i) s (x i) (y i)) atTop (𝓝 (L v u))

lemma bad_subsequence {p : ℕ → Prop} (h : ¬ ∀ᶠ N in atTop, p N) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ i, ¬ p (φ i) := by
  choose f hf hp using frequently_atTop.mp (not_eventually.mp h)
  obtain ⟨ψ, _, hψ⟩ := strictMono_subseq_of_tendsto_atTop (tendsto_atTop_mono hf tendsto_id)
  exact ⟨f ∘ ψ, hψ, fun i => hp (ψ i)⟩

private lemma transfer_threshold {f s w : ℕ → ℝ} {F S W c ε : ℝ}
    (hf : Tendsto f atTop (𝓝 F)) (hs : Tendsto s atTop (𝓝 S))
    (hw : Tendsto w atTop (𝓝 W)) (h₁ : F ≤ c → S ≤ W)
    (h₂ : S < W → F < c) (he : 0 < ε) :
    ∀ᶠ i in atTop, (f i ≤ c → s i ≤ w i + ε) ∧ (s i ≤ w i - ε → f i ≤ c) := by
  apply Eventually.and
  · by_cases h : F ≤ c
    · exact (hs.eventually_lt (hw.add_const ε) (by linarith [h₁ h])).mono fun _ h _ => h.le
    · exact (hf.eventually (lt_mem_nhds (not_le.mp h))).mono fun _ h h' => (h'.not_gt h).elim
  · by_cases h : S < W
    · exact (hf.eventually (gt_mem_nhds (h₂ h))).mono fun _ h _ => le_of_lt h
    · exact ((hw.sub_const ε).eventually_lt hs (by linarith)).mono fun _ h h' => (h.not_ge h').elim

/-- In a bounded scaled gap, every possible sample converges to the
same limit as the left endpoint, even on intervals at the walls. -/
lemma sample_tendsto {x y z : ℕ → ℝ} {k : ℕ → ℝ} {u v : ℝ}
    (hk : Tendsto k atTop atTop) (hx : Tendsto x atTop (𝓝 u))
    (hl : Tendsto (fun i => k i * (y i - x i)) atTop (𝓝 v))
    (hz : ∀ i, z i ∈ Icc (x i) (y i)) : Tendsto z atTop (𝓝 u) := by
  have hy : Tendsto y atTop (𝓝 u) := by
    have hh := (hl.div_atTop hk).add hx
    rw [zero_add] at hh
    apply hh.congr'
    filter_upwards [hk.eventually_gt_atTop 0] with i hi
    rw [mul_div_cancel_left₀ _ hi.ne', sub_add_cancel]
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hx hy
    (Eventually.of_forall fun i => (hz i).1) (Eventually.of_forall fun i => (hz i).2)

variable {P : Problem} {c : ℝ} {g : ℝ → ℝ} {L : ℝ → ℝ → ℝ}

/-- Compactness converts the sequence test into the uniform epsilon law
for every bounded scaled length. Only the indicated two directions of
the weak and strict threshold tests are required. -/
theorem SequentialLaw.threshold (hl : SequentialLaw P L) (hf : Fine P)
    (hg : ContinuousOn g (Icc 0 1))
    (ht : ∀ u ∈ Icc (0:ℝ) 1, ∀ v ≥ 0, (L v u ≤ c → v ≤ g u) ∧ (v < g u → L v u < c)) :
    ThresholdLaw P c g := by
  intro B hB ε he
  apply eventually_all.mpr
  intro s
  by_contra hbad
  obtain ⟨φ, hφ, hφbad⟩ := bad_subsequence hbad
  have hex (i : ℕ) : ∃ x y z : ℝ, P.Edge (φ i) s x y ∧ x < y ∧
      (P.k (φ i):ℝ)*(y-x) ≤ B ∧ z ∈ Icc x y ∧
      ¬ ((P.cost (φ i) s x y ≤ c → (P.k (φ i):ℝ)*(y-x) ≤ g z + ε) ∧
         ((P.k (φ i):ℝ)*(y-x) ≤ g z - ε → P.cost (φ i) s x y ≤ c)) := by
    by_contra hn
    apply hφbad i
    intro x y hE hxy hlen z hz
    exact not_not.mp fun h => hn ⟨x, y, z, hE, hxy, hlen, hz, h⟩
  choose x y z hE hxy hlen hz hfail using hex
  let w := fun i => (P.k (φ i):ℝ)*(y i - x i)
  have hmem (i : ℕ) : (x i, w i) ∈ Icc (0:ℝ) 1 ×ˢ Icc (0:ℝ) B := by
    obtain ⟨hu, hv, hw⟩ := P.edge_bounds _ (hE i)
    exact ⟨⟨hu, hv.trans hw⟩, mul_nonneg (Nat.cast_nonneg _) (sub_nonneg.mpr hv), hlen i⟩
  obtain ⟨⟨u, v⟩, ⟨hu, hv⟩, ψ, hψ, hlim⟩ :=
    (isCompact_Icc.prod isCompact_Icc).tendsto_subseq (x := fun i => (x i, w i)) hmem
  have hx : Tendsto (x ∘ ψ) atTop (𝓝 u) := hlim.fst_nhds
  have hw : Tendsto (w ∘ ψ) atTop (𝓝 v) := hlim.snd_nhds
  have hk := hf.real_grow.comp (hφ.comp hψ).tendsto_atTop
  have hzlim : Tendsto (z ∘ ψ) atTop (𝓝 u) :=
    sample_tendsto (y := y ∘ ψ) hk hx hw (fun i => hz (ψ i))
  have hgz : Tendsto (g ∘ (z ∘ ψ)) atTop (𝓝 (g u)) := by
    refine (hg u hu).tendsto.comp (tendsto_nhdsWithin_iff.mpr ⟨hzlim, ?_⟩)
    refine Eventually.of_forall fun i => ?_
    obtain ⟨h₁, _, h₂⟩ := P.edge_bounds _ (hE (ψ i))
    exact Icc_subset_Icc h₁ h₂ (hz (ψ i))
  have hcost := hl s (φ ∘ ψ) (hφ.comp hψ) (x ∘ ψ) (y ∘ ψ)
    (fun i => ⟨hE (ψ i), hxy (ψ i)⟩) u v hx hw
  obtain ⟨i, hi⟩ := (transfer_threshold hcost hw hgz (ht _ hu _ hv.1).1
    (ht _ hu _ hv.1).2 he).exists
  exact hfail (ψ i) hi

theorem Assumptions.of_sequential {c₀ : ℝ} {G : ℝ → ℝ → ℝ}
    (hf : Fine P) (hc : Confined P) (hg : Family c₀ G) (hl : SequentialLaw P L)
    (ht : ∀ c > c₀, ∀ u ∈ Icc (0:ℝ) 1, ∀ v ≥ 0,
      (L v u ≤ c ↔ v ≤ G c u) ∧ (L v u < c ↔ v < G c u)) :
    Assumptions P c₀ G := by
  refine ⟨hf, hc, hg, fun c hd => hl.threshold hf (hg.positive hd).cont ?_⟩
  exact fun u hu v hv => ⟨(ht c hd u hu v hv).1.mp, (ht c hd u hu v hv).2.mpr⟩

end StructureCompetition.Spacing
