module

public import StructureCompetition.MatrixPolynomial.MaximalWords

/-!
# The antichain of closed component outputs (§2)

Here maximality is among the closures of images of actual connected
components, and equality is equality of sets of matrices. In particular the
classification counts neither repeated branch labels nor repeated closures.
-/

@[expose] public section

namespace StructureCompetition.MatrixPolynomial

variable {𝕜 : Type*} [RCLike 𝕜] {P : OddPosLeadPoly} {m n : ℕ}

section OddPosLeadPoly

/-- Inclusion-maximal distinct closed outputs, defined without using words. -/
def OddPosLeadPoly.maximalClosedOutputs (P : OddPosLeadPoly) (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    Set (Set (HermitianMat 𝕜 n)) :=
  {B | Maximal (· ∈ Set.range fun c => closure (compOutputs (𝕜 := 𝕜) (n := n) P c)) B}

end OddPosLeadPoly

theorem closure_compOutputs_eq_wordBox (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    closure (compOutputs P c) = wordBox P (componentWord P c) :=
  closedOutput_component_eq P c

section MaximalAlphabet

variable (e : MaximalAlphabet P m)

/-- A sorted word is realized by an actual component. -/
theorem MaximalAlphabet.exists_component (w : MonoWord n m) :
    ∃ c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P)),
      componentWord P c = e.letter ∘ w.val ∧ closure (compOutputs P c) = e.output w := by
  obtain ⟨c, hc⟩ := (componentWord_bijective (𝕜 := 𝕜) (n := n) P).2
    ⟨e.letter ∘ w.val, e.feasible w⟩
  have hw : componentWord P c = e.letter ∘ w.val := congrArg Subtype.val hc
  exact ⟨c, hw, by rw [closure_compOutputs_eq_wordBox, hw]; rfl⟩

theorem MaximalAlphabet.dominates_component
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    ∃ w : MonoWord n m, closure (compOutputs P c) ⊆ e.output w := by
  rw [closure_compOutputs_eq_wordBox]
  exact e.dominates_word _

theorem MaximalAlphabet.output_mem_maximalClosedOutputs (w : MonoWord n m) :
    e.output w ∈ P.maximalClosedOutputs 𝕜 n := by
  obtain ⟨c, _, hc⟩ := e.exists_component (𝕜 := 𝕜) w
  refine ⟨⟨c, hc⟩, ?_⟩
  rintro _ ⟨d, rfl⟩ hsub
  obtain ⟨v, hv⟩ := e.dominates_component d
  have h := (e.output_subset_output_iff (𝕜 := 𝕜) w v).mp (Set.Subset.trans hsub hv)
  exact h.symm ▸ hv

/-- One sorted word per distinct maximal closed output. -/
theorem MaximalAlphabet.mem_maximalClosedOutputs_iff_existsUnique (B : Set (HermitianMat 𝕜 n)) :
    B ∈ P.maximalClosedOutputs 𝕜 n ↔ ∃! w : MonoWord n m, e.output w = B := by
  constructor
  · intro h
    obtain ⟨c, rfl⟩ := h.1
    obtain ⟨w, hw⟩ := e.dominates_component c
    have h' := (e.output_mem_maximalClosedOutputs (𝕜 := 𝕜) w).1
    have heq := Set.Subset.antisymm (h.2 h' hw) hw
    exact ⟨w, heq, fun v hv => e.output_injective (hv.trans heq.symm)⟩
  · rintro ⟨w, rfl, _⟩
    exact e.output_mem_maximalClosedOutputs w

theorem MaximalAlphabet.maximalClosedOutputs_eq_range (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    P.maximalClosedOutputs 𝕜 n = Set.range (e.output (𝕜 := 𝕜) (n := n)) := by
  ext B
  exact ⟨fun h => ((e.mem_maximalClosedOutputs_iff_existsUnique B).mp h).exists,
    by rintro ⟨w, rfl⟩; exact e.output_mem_maximalClosedOutputs w⟩

include e in
theorem MaximalAlphabet.ncard_maximalClosedOutputs (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (P.maximalClosedOutputs 𝕜 n).ncard = Nat.choose (n + m - 1) n := by
  rw [e.maximalClosedOutputs_eq_range, Set.ncard_range_of_injective e.output_injective,
    card_monoWord n m (P.tau_pos.trans e.tau_le)]

end MaximalAlphabet

/-- A representative-free test for a specific component, allowing any
choice among branches whose scalar ranges are identical. -/
theorem closure_compOutputs_mem_maximal_iff (P : OddPosLeadPoly)
    (c : ConnectedComponents (robustLocus (matPoly (𝕜 := 𝕜) (n := n) P))) :
    closure (compOutputs P c) ∈ P.maximalClosedOutputs 𝕜 n ↔
      (∀ i, (P.closedRange (componentWord P c i)).toSet ∈ P.maximalScalarRanges) ∧
      Monotone (fun i => (P.closedRange (componentWord P c i)).lo) ∧
      Monotone (fun i => (P.closedRange (componentWord P c i)).hi) := by
  let e := P.exists_maximalAlphabet.some
  rw [closure_compOutputs_eq_wordBox]
  constructor
  · intro h
    obtain ⟨w, hw, _⟩ := (e.mem_maximalClosedOutputs_iff_existsUnique _).mp h
    have heq := (e.output_subset_iff (𝕜 := 𝕜) w _).mp hw.subset
    have h₁ i := ClosedInterval.toSet_subset_iff.mp (heq i).subset
    have h₂ i := ClosedInterval.toSet_subset_iff.mp (heq i).symm.subset
    refine ⟨fun i => (heq i) ▸ e.maximal (w.val i), ?_, ?_⟩
    · exact fun i j hij =>
        (h₁ i).1.trans ((e.lo.monotone (w.property hij)).trans (h₂ j).1)
    · exact fun i j hij =>
        (h₂ i).2.trans ((e.hi.monotone (w.property hij)).trans (h₁ j).2)
  · rintro ⟨hmax, hlo, hhi⟩
    refine ⟨⟨c, closure_compOutputs_eq_wordBox P c⟩, ?_⟩
    rintro _ ⟨d, rfl⟩ hsub
    change wordBox P (componentWord P c) ⊆ closure (compOutputs P d) at hsub
    change closure (compOutputs P d) ⊆ wordBox P (componentWord P c)
    rw [closure_compOutputs_eq_wordBox] at hsub ⊢
    have h := (wordBox_subset_iff (𝕜 := 𝕜) P _ _ hlo hhi).mp hsub
    exact wordBox_mono P (fun i => (P.mem_maximalScalarRanges_iff _).mp (hmax i) _ (h i))

theorem OddPosLeadPoly.ncard_maximalClosedOutputs (P : OddPosLeadPoly)
    (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) :
    (P.maximalClosedOutputs 𝕜 n).ncard =
      Nat.choose (n + P.maximalScalarRanges.ncard - 1) n :=
  P.exists_maximalAlphabet.some.ncard_maximalClosedOutputs 𝕜 n

end StructureCompetition.MatrixPolynomial
