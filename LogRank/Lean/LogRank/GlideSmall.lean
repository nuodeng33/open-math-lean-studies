module

public import LogRank.GlideLarge

/-! With small oscillation a threshold from the original space
already decodes every uncorrupted column, without looking at the word. -/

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

open LogRank.Bracket Literals
variable [Fintype Y]

def predict (A : Finset Y) (y : Y) := decide (y ∈ A)

def Seen (f : X → Y → Bool) (W : Submodule ℝ (Y → ℝ)) (g : Y → Bool) :=
  ∃ u ∈ W, thin (bitMatrix f).rank*(diff g (predict (region u))).card < Fintype.card Y

theorem small (h₁ : 1 ∈ W) (hv : v ∈ W) (hd : δ < 1/4)
    (hn : Near f l v c g δ) (hs : ∀ p q, c q-c p ≤ 1/2) : Seen f W g := by
  obtain ⟨p,_,hp⟩ := exists_min_image (univ : Finset (Fin t → Bool)) c univ_nonempty
  refine ⟨_,offset h₁ hv (c p-1/4),?_⟩
  apply lt_of_le_of_lt _ (error_set hn)
  apply Nat.mul_le_mul_left
  apply card_le_card
  intro y hy
  refine mem_filter.mpr ⟨mem_univ _,?_⟩
  by_contra! he
  have ha := constant_side (hp _ (mem_univ (reply f l y))) (hs p _) (he.trans_lt hd)
  apply (mem_filter.mp hy).2
  simp only [predict,in_region]
  exact ha.symm

theorem find (hr : 64 ≤ r) (hk : k ≤ r) (hp : 0 < k) (hw : finrank ℝ W ≤ k)
    [Nonempty Y] :
    ∃ D : Finset (Finset Y), D.card ≤ r^(20*k) ∧
      ∀ v ∈ W, ∃ A ∈ D, A ⊆ region v ∧ thin r*(region v \ A).card < Fintype.card Y := by
  have h₁ : r ≤ r^3 := by
    simpa using Nat.pow_le_pow_right (by omega : 0 < r) (by decide : 1 ≤ 3)
  obtain ⟨D,hD,he⟩ := sampling (r:=r^3) (show 2 ≤ r^3 by omega) (hk.trans h₁) hp
    (scale_le hr) (show 0 < Braid.scale r by unfold Braid.scale;positivity) hw
  refine ⟨D,hD.trans (amount_le hr hk (scale_le hr)),fun v hv => ?_⟩
  obtain ⟨A,hA,ha,ha'⟩ := he v hv
  exact ⟨A,hA,ha,lt_of_le_of_lt (Nat.mul_le_mul_right _
    (by unfold thin Braid.scale;omega : thin r ≤ 2*Braid.scale r)) ha'⟩

end LogRank.Glide
