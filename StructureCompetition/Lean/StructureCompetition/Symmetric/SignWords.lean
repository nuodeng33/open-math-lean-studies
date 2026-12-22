module

public import StructureCompetition.Symmetric.Elimination

@[expose] public section
open scoped Matrix Matrix.Norms.Elementwise Topology
open Filter
namespace StructureCompetition.RankOneAtom
open HermMat
variable {𝕜 : Type*} [RCLike 𝕜] {n m : ℕ}


noncomputable def word (A : Fin m → RankOneAtom 𝕜 n) : Fin m → Bool :=
  fun i => atomSignBool (A i)

def weight (w : Fin m → Bool) : ℕ :=
  (Finset.univ.filter fun i => w i = true).card

lemma weight_le (w : Fin m → Bool) : weight w ≤ m := by
  simpa [weight] using Finset.card_filter_le Finset.univ (fun i => w i = true)

lemma weight_word (A : Fin m → RankOneAtom 𝕜 n) :
    weight (word A) = (Finset.univ.filter fun i => 0 < atomTrace (A i)).card := by
  simp [weight, word, atomSignBool]

lemma perm_of_weight (v w : Fin m → Bool) (h : weight v = weight w) :
    ∃ e : Equiv.Perm (Fin m), ∀ i, v (e i) = w i := by
  let P := fun i => w i = true
  let Q := fun i => v i = true
  have h1 : Fintype.card {i // P i} = Fintype.card {i // Q i} := by
    rw [Fintype.card_subtype, Fintype.card_subtype]; exact h.symm
  have h2 : Fintype.card {i // ¬P i} = Fintype.card {i // ¬Q i} := by
    rw [Fintype.card_subtype_compl, Fintype.card_subtype_compl, h1]
  let a := Fintype.equivOfCardEq h1
  let b := Fintype.equivOfCardEq h2
  refine ⟨(Equiv.sumCompl P).symm.trans ((Equiv.sumCongr a b).trans (Equiv.sumCompl Q)), ?_⟩
  intro i
  by_cases hi : P i
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_pos hi]
    exact (a ⟨i,hi⟩).2.trans hi.symm
  · simp only [Equiv.trans_apply, Equiv.sumCompl_symm_apply_of_neg hi]
    exact (Bool.eq_false_iff.mpr (b ⟨i,hi⟩).2).trans (Bool.eq_false_iff.mpr hi).symm

def wordFiber (𝕜 : Type*) [RCLike 𝕜] (n : ℕ) (w : Fin m → Bool) :=
  {A | A ∈ robustLocus (effMap 𝕜 n m) ∧ word A = w}

theorem wordFiber_image (h2 : 2 ≤ m) (hm : m ≤ n) (w : Fin m → Bool) :
    effMap 𝕜 n m '' wordFiber 𝕜 n w = stratum 𝕜 n m (weight w) := by
  rw [← fullCount_image (weight_le w)]
  apply Set.Subset.antisymm
  · rintro _ ⟨A,⟨ha,rfl⟩,rfl⟩
    exact ⟨A,⟨robust_full_rank h2 hm ha, (weight_word A).symm⟩,rfl⟩
  rintro _ ⟨A,⟨hr,hc⟩,rfl⟩
  obtain ⟨e,he⟩ := perm_of_weight (word A) w ((weight_word A).trans hc)
  have hs : effMap 𝕜 n m (A ∘ e) = effMap 𝕜 n m A := Equiv.sum_comp e fun i => (A i).1
  refine ⟨A ∘ e, ⟨(robust_iff_full_rank h2 hm _).mpr ?_, funext he⟩, hs⟩
  rw [hs, hr]

theorem wordFiber_closure (h2 : 2 ≤ m) (hm : m ≤ n) (w : Fin m → Bool) :
    closure (effMap 𝕜 n m '' wordFiber 𝕜 n w) = sigLocus 𝕜 n m (weight w) := by
  rw [wordFiber_image h2 hm, closure_stratum (weight_le w) hm]

theorem wordFiber_nonempty (h2 : 2 ≤ m) (hm : m ≤ n) (w : Fin m → Bool) :
    (wordFiber 𝕜 n w).Nonempty := by
  have hz : (0 : HermMat 𝕜 n) ∈ closure (effMap 𝕜 n m '' wordFiber 𝕜 n w) := by
    rw [wordFiber_closure h2 hm]
    simp [sigLocus, posIndex, negIndex, eigDesc_zero]
  obtain ⟨_, -, A,hA,-⟩ := mem_closure_iff.mp hz Set.univ isOpen_univ trivial
  exact ⟨A,hA⟩

theorem word_constant (h2 : 2 ≤ m) (hm : m ≤ n) {S : Set (Fin m → RankOneAtom 𝕜 n)}
    (hc : IsPreconnected S) (hs : S ⊆ robustLocus (effMap 𝕜 n m))
    {A B : Fin m → RankOneAtom 𝕜 n} (ha : A ∈ S) (hb : B ∈ S) :
    word A = word B := by
  funext i
  have hpos : ∀ X ∈ S, ∀ Y ∈ S, 0 < atomTrace (X i) → 0 < atomTrace (Y i) := by
    intro X hx Y hy hX
    by_contra! hY
    obtain ⟨Z,hz,he⟩ := hc.intermediate_value hy hx
      (continuous_atomTrace.comp (continuous_apply i)).continuousOn
        (show (0 : ℝ) ∈ Set.Icc (atomTrace (Y i)) (atomTrace (X i)) from ⟨hY,hX.le⟩)
    exact (atomTrace_ne_zero_iff _).mpr (robust_no_zero h2 hm (hs hz) i) he
  simp [word, atomSignBool, show (0 < atomTrace (A i)) ↔ 0 < atomTrace (B i) from
    ⟨hpos A ha B hb, hpos B hb A ha⟩]

/-- The ordered labels inject into the component space. This direction
does not assume that a sign fiber is connected or that components are finite. -/
theorem word_embedding (𝕜 : Type*) [RCLike 𝕜] (h2 : 2 ≤ m) (hm : m ≤ n) :
    Nonempty ((Fin m → Bool) ↪ ConnectedComponents (robustLocus (effMap 𝕜 n m))) := by
  choose A hA using fun w : Fin m → Bool => wordFiber_nonempty (𝕜 := 𝕜) h2 hm w
  let c := fun w => ConnectedComponents.mk (⟨A w,(hA w).1⟩ : robustLocus (effMap 𝕜 n m))
  refine ⟨⟨c, fun v w he => ?_⟩⟩
  have hv : A v ∈ componentSet (effMap 𝕜 n m) (c w) := ⟨(hA v).1,he⟩
  have hw : A w ∈ componentSet (effMap 𝕜 n m) (c w) := ⟨(hA w).1,rfl⟩
  exact (hA v).2.symm.trans ((word_constant h2 hm (isConnected_componentSet _ _).isPreconnected
    (componentSet_subset_robustLocus _ _) hv hw).trans (hA w).2)

end StructureCompetition.RankOneAtom
