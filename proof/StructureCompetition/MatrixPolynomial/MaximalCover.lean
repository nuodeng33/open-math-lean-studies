module

public import StructureCompetition.MatrixPolynomial.MaximalOutputs

/-!
# A minimum cover inside the maximal antichain (§2)

We select a minimum scalar cover from the maximal alphabet, then use all
sorted words on that subalphabet. The lower bound applies to arbitrary
families of actual component closures, including those outside the antichain.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

variable {𝕜 : Type*} [RCLike 𝕜] {P : OddPosLeadPoly} {m n : ℕ}

section MaximalAlphabet

variable (e : MaximalAlphabet P m)

/-- Enlarging each member of a minimum scalar cover and removing repeats
still yields exactly `P.tau` letters. -/
theorem MaximalAlphabet.exists_minimum_subalphabet :
    ∃ f : Fin P.tau ↪o Fin m, ∀ x : ℝ, ∃ j, x ∈ (P.closedRange (e.letter (f j))).toSet := by
  obtain ⟨T, hT, hcov⟩ := exists_minCover P.closedRange Set.univ P.closedRange_covers_univ
  choose u hu using e.dominates
  let S := T.image u
  have hS (x : ℝ) : ∃ i ∈ S, x ∈ (P.closedRange (e.letter i)).toSet := by
    obtain ⟨k, hk, hx⟩ := Set.mem_iUnion₂.mp (hcov (Set.mem_univ x))
    exact ⟨u k, Finset.mem_image_of_mem _ hk, hu k hx⟩
  have hcard : S.card = P.tau := by
    refine le_antisymm (Finset.card_image_le.trans hT.le) ?_
    have h : IsIntervalCover P.closedRange Set.univ (S.image e.letter) := by
      intro x _
      obtain ⟨i, hi, hx⟩ := hS x
      exact Set.mem_iUnion₂.mpr ⟨e.letter i, Finset.mem_image_of_mem _ hi, hx⟩
    exact (minCoverCount_le_of_cover _ _ h).trans Finset.card_image_le
  refine ⟨S.orderEmbOfFin hcard, fun x => ?_⟩
  obtain ⟨i, hi, hx⟩ := hS x
  have h : i ∈ Set.range (S.orderEmbOfFin hcard) := by
    rw [Finset.range_orderEmbOfFin]
    exact hi
  obtain ⟨j, rfl⟩ := h
  exact ⟨j, hx⟩

/-- All sorted words on the chosen subalphabet, as an injective family of
maximal closed matrix outputs. -/
theorem MaximalAlphabet.minimum_cover_by_words (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ∃ g : MonoWord n P.tau ↪ MonoWord n m,
      ∀ Y : HermitianMat 𝕜 n, ∃ w, Y ∈ e.output (g w) := by
  obtain ⟨f, hf⟩ := e.exists_minimum_subalphabet
  let g : MonoWord n P.tau ↪ MonoWord n m :=
    ⟨fun w => ⟨f ∘ w.val, f.monotone.comp w.property⟩, by
      intro u v h
      exact Subtype.ext (funext fun i => f.injective (congrFun (congrArg Subtype.val h) i))⟩
  refine ⟨g, fun Y => ?_⟩
  choose v hv using fun i => hf (HermitianMat.sortedEig Y i)
  obtain ⟨w, hw⟩ := mem_sorted_word_of_monotone_intervals
    (fun i => P.closedRange (e.letter (f i))) (e.lo.monotone.comp f.monotone)
    (e.hi.monotone.comp f.monotone) (HermitianMat.sortedEig_monotone Y) hv
  exact ⟨w, hw⟩

end MaximalAlphabet

/-- Counting distinct sets gives the same lower bound as counting labels. -/
theorem global_lower_bound_closed_outputs (P : OddPosLeadPoly)
    (T : Finset (Set (HermitianMat 𝕜 n)))
    (hT : (T : Set (Set (HermitianMat 𝕜 n))) ⊆ Set.range (fun c => closure (compOutputs P c)))
    (hcov : ⋃₀ (T : Set (Set (HermitianMat 𝕜 n))) = Set.univ) :
    Nat.choose (n + P.tau - 1) n ≤ T.card := by
  classical
  choose f hf using fun B : T => hT B.property
  have h : Set.univ ⊆ ⋃ c ∈ T.attach.image f, closure (compOutputs P c) := by
    intro Y _
    obtain ⟨B, hB, hY⟩ := Set.sUnion_eq_univ_iff.mp hcov Y
    let b : T := ⟨B, hB⟩
    refine Set.mem_iUnion₂.mpr ⟨f b, Finset.mem_image_of_mem _ (Finset.mem_attach T b), ?_⟩
    rw [show closure (compOutputs P (f b)) = B from hf b]
    exact hY
  exact ((exact_global_strategy_count (𝕜 := 𝕜) (n := n) P).2 _ h).trans
    (Finset.card_image_le.trans Finset.card_attach.le)

section OddPosLeadPoly

/-- Restricting to maximal outputs preserves the optimum. -/
theorem OddPosLeadPoly.minimum_cover_maximalClosedOutputs (P : OddPosLeadPoly)
    (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    IsLeast {j : ℕ | ∃ T : Finset (Set (HermitianMat 𝕜 n)),
      (T : Set (Set (HermitianMat 𝕜 n))) ⊆ P.maximalClosedOutputs 𝕜 n ∧ ⋃₀ (T : Set (Set (HermitianMat 𝕜 n))) = Set.univ ∧ T.card = j}
      (Nat.choose (n + P.tau - 1) n) := by
  classical
  let e := P.exists_maximalAlphabet.some
  obtain ⟨g, hg⟩ := e.minimum_cover_by_words 𝕜 n
  let f := e.output (𝕜 := 𝕜) ∘ g
  constructor
  · refine ⟨Finset.univ.image f, ?_, ?_, ?_⟩
    · intro B hB
      obtain ⟨w, _, rfl⟩ := Finset.mem_image.mp hB
      exact e.output_mem_maximalClosedOutputs _
    · rw [Set.sUnion_eq_univ_iff]
      intro Y
      obtain ⟨w, hw⟩ := hg Y
      exact ⟨f w, Finset.mem_image_of_mem _ (Finset.mem_univ w), hw⟩
    · have hf : Function.Injective f := e.output_injective.comp g.injective
      rw [Finset.card_image_of_injective _ hf, Finset.card_univ, ← Nat.card_eq_fintype_card,
        card_monoWord _ _ P.tau_pos]
  · rintro _ ⟨T, hT, hcov, rfl⟩
    exact global_lower_bound_closed_outputs P T (fun _ hB => (hT hB).1) hcov

theorem OddPosLeadPoly.sUnion_maximalClosedOutputs (P : OddPosLeadPoly) (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    ⋃₀ P.maximalClosedOutputs 𝕜 n = Set.univ := by
  obtain ⟨T, hT, hcov, _⟩ := (P.minimum_cover_maximalClosedOutputs 𝕜 n).1
  rw [Set.sUnion_eq_univ_iff]
  intro Y
  obtain ⟨B, hB, hY⟩ := Set.sUnion_eq_univ_iff.mp hcov Y
  exact ⟨B, hT hB, hY⟩

/-- For positive matrix size, a strict saving occurs exactly when the
minimum scalar cover omits at least one distinct maximal range. -/
theorem OddPosLeadPoly.minimum_lt_maximalClosedOutputs_iff (P : OddPosLeadPoly)
    (𝕜 : Type*) [RCLike 𝕜] (hn : 1 ≤ n) :
    Nat.choose (n + P.tau - 1) n < (P.maximalClosedOutputs 𝕜 n).ncard ↔
      P.tau < P.maximalScalarRanges.ncard := by
  rw [P.ncard_maximalClosedOutputs]
  constructor
  · intro h
    by_contra! hle
    exact h.not_ge (Nat.choose_le_choose _ (by omega))
  · intro h
    obtain _ | k := n
    · omega
    have ht := P.tau_pos
    have hpos : 0 < Nat.choose (k + 1 + P.tau - 1) k := Nat.choose_pos (by omega)
    apply lt_of_lt_of_le _ (Nat.choose_le_choose _ (show (k + 1 + P.tau - 1) + 1 ≤
      k + 1 + P.maximalScalarRanges.ncard - 1 by omega))
    rw [Nat.choose_succ_succ]
    exact Nat.lt_add_of_pos_left hpos

end OddPosLeadPoly

end StructureCompetition.MatrixPolynomial
