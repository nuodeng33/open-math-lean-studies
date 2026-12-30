module

public import LogRank.BraidBasis

/-! Each large intersection of two strict halfspaces retains many
indices of every word. The score spaces can be unrelated to the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Glide

open Finset Real
open scoped Classical
open Matrix Module LogRankConjecture Echo Braid
variable {X Y Z I : Type} {f : X → Y → Bool} {a b d h k m n r s t : ℕ}
variable {W : Submodule ℝ (Y → ℝ)} {v w : Y → ℝ} {g : Y → Bool} {δ : ℝ}
variable {l : Fin t → X} {c : (Fin t → Bool) → ℝ}

open LogRank.Bracket

variable [Fintype Y]

def Windows (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (l : Fin t → X) :=
  let r := (bitMatrix f).rank
  ∀ v ∈ W, ∀ w ∈ W, Fintype.card Y ≤ 4*(r+1)^2*(region v ∩ region w).card →
    ∀ b : Fin t → Bool, Fintype.card Y ≤ Braid.charge r t*(fiber f (region v ∩ region w) l b).card

theorem choose [Fintype X] [Fintype I] (hc : Stable f d a) (hr : 64 ≤ (bitMatrix f).rank)
    (hk : k ≤ (bitMatrix f).rank) (hp : 0 < k) (ht : t ≤ (bitMatrix f).rank)
    (hi : Fintype.card I ≤ (bitMatrix f).rank^m)
    (U : I → Submodule ℝ (Y → ℝ)) (hw : ∀ i, finrank ℝ (U i) ≤ k)
    (ha : 40*k+5*t+6+m ≤ a) :
    ∃ l : Fin (bitMatrix f).rank ↪ X, LinearIndependent ℝ ((bitMatrix f).row ∘ l) ∧
      ∀ e : Fin t ↪ Fin (bitMatrix f).rank, ∀ i, Windows f (U i) (l ∘ e) := by
  let _ := hc.right
  let r := (bitMatrix f).rank
  have h₁ : r ≤ r^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < r by unfold r;omega) (by decide : 1 ≤ 3)
  choose D hD he using fun i => sampling (r:=r^3) (show 2 ≤ r^3 by unfold r at *;omega)
    (hk.trans h₁) hp (scale_le hr) (show 0 < scale r by unfold scale;positivity) (hw i)
  let C i := pairs (D i) (scale r)
  have hb (i) : (C i).card ≤ r^(40*k) := by
    apply ((card_filter_le ..).trans card_image_le).trans
    rw [card_product,show 40*k = 20*k+20*k by omega,pow_add]
    have hh := (hD i).trans (amount_le hr hk (scale_le hr))
    exact Nat.mul_le_mul hh hh
  obtain ⟨l,hl,hy⟩ := SpanList.simultaneously hc (by omega) (by omega) ht hi
    (fun i => Works f (C i)) (fun i => all_words hc hr ht (hb i)
      (fun _ h => (mem_filter.mp h).2) (by omega))
  refine ⟨l,hl,fun e i v hv w hw' hh b => ?_⟩
  obtain ⟨A,hA,he'⟩ := inside_pair (he i) hv hw' hh
  exact (hy e i A hA b).trans (Nat.mul_le_mul_left _ (card_le_card (filter_subset_filter _ he')))

end LogRank.Glide
