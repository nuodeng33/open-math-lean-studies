module

public import LogRank.BraidLibrary
public import LogRank.BraidOrders

/-! One basis passes the product tests in all the prescribed spaces.
Each word retains a quantitative part of every nonempty support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Braid

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Greedy Echo
variable {X Y Z I E : Type} {f : X → Y → Bool} {a b d h k m n r s t u : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {A B : Finset Y}

open LogRank.Bracket

variable [Fintype X] [Fintype Y]

def charge (r t : ℕ) := scale r*Bracket.rate r^t

def Preserves (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (l : Fin t → X) :=
  ∀ v ∈ W, ∀ w ∈ W, v*w ≠ 0 → ∀ b : Fin t → Bool,
    Fintype.card Y ≤ charge (bitMatrix f).rank t*(fiber f (locus (v*w)) l b).card

omit [Fintype X] in
theorem safeguards {D : Finset (Finset Y)} {l : Fin t → X}
    (hd : Catalogue W (bitMatrix f).rank k D) (hl : Works f D l) :
    Preserves f W l := by
  intro v hv w hw hn b
  obtain ⟨A,hA,ha⟩ := hd.2.2 v hv w hw hn
  exact (hl A hA b).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ ha)))

theorem basis [Fintype I] (hc : Stable f 2 a) (hr : 64 ≤ (bitMatrix f).rank)
    (hk : k ≤ (bitMatrix f).rank) (hp : 0 < k) (ht : t ≤ (bitMatrix f).rank)
    (hi : Fintype.card I ≤ (bitMatrix f).rank^m)
    (U : I → Submodule ℝ (Y → ℝ)) (hw : ∀ i, finrank ℝ (U i) ≤ k)
    (hu : ∀ i, U i ≤ forms f 1) (ha : 40*k+5*t+6+m ≤ a) :
    ∃ l : Fin (bitMatrix f).rank ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin t ↪ Fin (bitMatrix f).rank, ∀ i, Preserves f (U i) (l ∘ e) := by
  choose D hD using fun i => library hc (by omega) hr hk hp (hw i) (hu i)
  obtain ⟨l,hl,he⟩ := SpanList.simultaneously hc (by omega) (by omega) ht hi
    (fun i => Works f (D i)) (fun i => all_words hc hr ht (hD i).1 (hD i).2.1 (by omega))
  exact ⟨l,hl,fun e i => safeguards (hD i) (he e i)⟩

end LogRank.Braid
