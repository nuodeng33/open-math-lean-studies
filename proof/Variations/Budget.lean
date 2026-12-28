module

public import Variations.Charges

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {b n i j : ℕ}
  {P : Route K} {S T : Directions K}

namespace Route

lemma top_finite : finite (⊤ : Directions K) := by
  unfold finite
  infer_instance

lemma top_rank : codim (⊤ : Directions K) = 0 := finrank_zero_of_subsingleton

def restrict (S : Directions K) (A : Finset K) := S ⊓ (observe A).ker

lemma restrict_mem {d : Diff K} {A : Finset K} :
    d ∈ restrict S A ↔ d ∈ S ∧ ∀ a ∈ A, d a = 0 := by
  rw [restrict,Submodule.mem_inf,LinearMap.mem_ker]
  apply and_congr_right'
  constructor
  · intro h a ha
    exact congrFun h ⟨a,ha⟩
  exact fun h => funext fun a => h _ a.property

lemma restrict_finite (h : finite S) (A : Finset K) :
    finite (restrict S A) ∧ codim (restrict S A) ≤ codim S + A.card := by
  unfold finite at h
  obtain ⟨fin,le⟩ := subkernel S (observe A)
  rw [Module.finrank_pi,Fintype.card_coe] at le
  exact ⟨fin,le⟩

def penalty (P : Route K) (S T : Directions K) (i : ℕ) := P.loss S i - P.loss T i

/-- Extra restrictions consume their codimension only once, even when
the same scalars depend on many later gates of this program. -/
theorem Valid.penalty_total (h : P.Valid b n) (sub : S ≤ T) (fs : finite S) (ft : finite T) :
    ∑ i ∈ Finset.range n, P.penalty S T i ≤ codim S - codim T := by
  obtain ⟨f,le⟩ := h.total le_rfl fs
  obtain ⟨_,le'⟩ := h.total le_rfl ft
  unfold finite at f
  have mono : codim (P.freeze T n) ≤ codim (P.freeze S n) := codim_mono (P.freeze_mono sub n)
  unfold penalty
  rw [Finset.sum_tsub_distrib (Finset.range n) (fun i hi => h.loss_mono (Finset.mem_range.mp hi) sub)]
  omega

theorem Valid.restrict_total (h : P.Valid b n) (fs : finite S) (A : Finset K) :
    ∑ i ∈ Finset.range n, P.penalty (restrict S A) S i ≤ A.card := by
  obtain ⟨ft,cod⟩ := restrict_finite fs A
  exact (h.penalty_total (S := restrict S A) inf_le_left ft fs).trans (by omega)

theorem Valid.restrict_single (h : P.Valid b n) (fs : finite S) (A : Finset K) (hi : i < n) :
    P.loss (restrict S A) i ≤ P.loss S i + A.card := by
  have le : P.penalty (restrict S A) S i ≤ A.card :=
    (Finset.single_le_sum (f := P.penalty (restrict S A) S)
      (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr hi)).trans (h.restrict_total fs A)
  unfold penalty at le
  omega

end Route

end
end MultiplicationBudget.Variations
