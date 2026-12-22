module

public import Variations.Rows

@[expose] public section
namespace MultiplicationBudget.Variations
open Polynomial CutRanks
noncomputable section

open Module Submodule ReverseBounds

variable {K : Type} [Field K] [CharZero K] {A B J I C : Finset ℕ}
  {i j n m k M L R N b r : ℕ} {P : Route K} {X W : Space K}

omit [CharZero K] in
lemma low_mono (h : M ≤ L) : low K M ≤ low K L :=
  fun _ hx => mem_low.mpr ((mem_low.mp hx).trans h)

lemma sdiff_count (h : A.card = 6*N) (le : (J ∩ A).card ≤ 2*N) : 4*N ≤ (A \ J).card := by
  have he := Finset.card_sdiff_add_card_inter A J
  rw [Finset.inter_comm] at he
  omega

namespace Route

structure Selected (P : Route K) (X W : Space K) (n k N M r : ℕ) (A : Finset ℕ)
    (x : ℕ → K[X]) (Γ : ℕ → Finset K) : Prop where
  size : 4*N ≤ A.card
  start : X ≤ low K M
  old : ∀ i ∈ A, X ≤ P.V i
  cut : ∀ i ∈ A, i < k
  good : ∀ i ∈ A, P.Good N n i
  height : ∀ i ∈ A, M+2*r < P.a i
  raised : ∀ i ∈ A, P.a i < P.z i
  rows : ∀ i ∈ A, P.Row W M N i (x i) (Γ i)

lemma select_rows (h : P.Valid b n) (batch : P.Batch n N M L r A) (sub : A ⊆ I)
    (hx : X ≤ low K M) (old : ∀ i ∈ A, X ≤ P.V i) (cut : ∀ i ∈ A, i < k)
    (previous : ∀ i ∈ A, ∀ j ∈ I, j < i → j ∉ A → (P.product j).natDegree ≤ M)
    (e : Echelon (W ⊔ X) P.product I J) (le : (J ∩ A).card ≤ 2*N) :
    ∃ x Γ, P.Selected X W n k N M r (A \ J) x Γ := by
  have exists_rows (i : ℕ) (hi : i ∈ A \ J) : ∃ x Γ, P.Row W M N i x Γ := by
    obtain ⟨mem,no⟩ := Finset.mem_sdiff.mp hi
    apply h.make_row (batch.good i mem).1 le
    have inc : W ⊔ X ⊔ collect P.product (prior J i) ≤
        (W ⊔ low K M) ⊔ collect P.product (prior (J ∩ A) i) := by
      refine sup_le ((sup_le_sup_left hx W).trans le_sup_left) (collected ?_)
      intro j hj
      obtain ⟨jj,lt⟩ := Finset.mem_filter.mp hj
      by_cases inA : j ∈ A
      · exact mem_sup_right (at_mem _ (Finset.mem_filter.mpr ⟨Finset.mem_inter.mpr ⟨jj,inA⟩,lt⟩))
      exact mem_sup_left (mem_sup_right (mem_low.mpr (previous i mem j (e.sub jj) lt inA)))
    exact inc (e.earlier i (sub mem) no)
  choose! x Γ row using exists_rows
  have sub' : A \ J ⊆ A := Finset.sdiff_subset
  exact ⟨x,Γ,sdiff_count batch.card le,hx,fun i hi => old i (sub' hi),
    fun i hi => cut i (sub' hi),fun i hi => batch.good i (sub' hi),
    fun i hi => batch.height i (sub' hi),fun i hi => batch.raised i (sub' hi),row⟩

end Route

end
end MultiplicationBudget.Variations
