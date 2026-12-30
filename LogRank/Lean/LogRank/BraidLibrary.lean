module

public import LogRank.BraidProduct
public import LogRank.BraidSplit
public import LogRank.BraidMeet
public import LogRank.BraidSize

/-! One family of large subsets certifies the supports of every pair
of affine scores in the space. Its exponent is linear in the dimension. -/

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

def Catalogue (W : Submodule ℝ (Y → ℝ)) (r k : ℕ) (D : Finset (Finset Y)) :=
  D.card ≤ r^(40*k) ∧ (∀ A ∈ D, Fintype.card Y ≤ scale r*A.card) ∧
    ∀ v ∈ W, ∀ w ∈ W, v*w ≠ 0 → ∃ A ∈ D, A ⊆ locus (v*w)

theorem library (hc : Stable f 2 a) (ha : 0 < a) (hr : 64 ≤ (bitMatrix f).rank)
    (hk : k ≤ (bitMatrix f).rank) (hp : 0 < k) (hw : finrank ℝ W ≤ k)
    (hu : W ≤ forms f 1) :
    ∃ D, Catalogue W (bitMatrix f).rank k D := by
  let _ := hc.right
  let r := (bitMatrix f).rank
  have h₁ : r ≤ r^3 := by
    simpa using Nat.pow_le_pow_right (show 0 < r by unfold r;omega) (by decide : 1 ≤ 3)
  obtain ⟨D,hD,he⟩ := sampling (r:=r^3) (show 2 ≤ r^3 by unfold r at *;omega)
    (hk.trans h₁) hp (scale_le hr) (show 0 < scale r by unfold scale;positivity) hw
  refine ⟨pairs D (scale r),?_,fun _ h => (mem_filter.mp h).2,?_⟩
  · apply ((card_filter_le ..).trans card_image_le).trans
    rw [card_product,show 40*k = 20*k+20*k by omega,pow_add]
    have hh := hD.trans (amount_le hr hk (scale_le hr))
    exact Nat.mul_le_mul hh hh
  intro v hv w hw' hn
  have h := content hc ha (multiply (hu hv) (hu hw')) hn
  obtain ⟨u,hm,z,hz,hs,ht⟩ := quadrant hv hw' h
  obtain ⟨B,hb,hb'⟩ := inside_pair he hm hz ht
  exact ⟨B,hb,hb'.trans hs⟩

end LogRank.Braid
