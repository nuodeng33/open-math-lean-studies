module

public import LogRank.MaskAvoidance

/-!
Choose two ambient spaces before any deletions. Then the mask
may depend on both surviving sets. It is allowed to have
arbitrary real entries and substantial rank.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Masking

open ProductGrowth Relations Unified Exceptional Matrix Finset

def Discount {X : Type} [Fintype X] (g : X → X → Bool) (h : ℕ) : Prop :=
  let M := bitMatrix g
  ∃ E F : Space X, dim E ≤ 2^capacity h ∧ dim F ≤ 2^capacity h ∧
    ∀ (A D : Finset X), Almost A (2^toll h) → Almost D (2^toll h) →
      let l := (Subtype.val : ↥A → X)
      let r := (Subtype.val : ↥D → X)
      ∃ N : Matrix ↥A ↥D ℝ, 0 < N.rank ∧
        space N ≤ pull l E ∧ space Nᵀ ≤ pull r F ∧
        Encoded (space N) (budget h) ∧ Encoded (space Nᵀ) (budget h) ∧
        budget h*(times (M.submatrix l r) N).rank + 4*M.rank*N.rank ≤ budget h*M.rank*N.rank

variable {X : Type} [Fintype X] {h H : ℕ} {g : X → X → Bool}

theorem Almost.weaken {A : Finset X} {i j : ℕ} (ha : Almost A j) (he : i ≤ j) :
    Almost A i := (Nat.mul_le_mul_right _ he).trans ha

theorem obstruction (hs : Screen g H) (hh : h ≤ H) : ¬ Discount g h := by
  have he : 2^toll h ≤ 2^toll H := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _))
  have hk : budget h ≤ budget H := Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hh _)
  have hm : 2^capacity h ≤ 2^capacity H := Nat.pow_le_pow_right (by decide)
    (Nat.mul_le_mul (Nat.add_le_add_right hk 1) hk)
  rintro ⟨E,F,hE,hF,hN⟩
  obtain ⟨A,D,ha,hd,ht⟩ := hs E F (hE.trans hm) (hF.trans hm)
  obtain ⟨N,hn,hnx,hny,hx,hy,hb⟩ := hN A D (ha.weaken he) (hd.weaken he)
  have ht' := ht N hn hnx hny (hx.mono hk) (hy.mono hk)
  have hu := upper ((bitMatrix g).submatrix (Subtype.val : ↥A → X)
    (Subtype.val : ↥D → X)) N
  have hv := hu.trans (Nat.mul_le_mul_right _ (Matrix.rank_submatrix_le _ _ _))
  have ht'' := Nat.mul_le_mul_left (budget H-budget h) hv
  rw [← Nat.sub_add_cancel hk] at ht'
  nlinarith only [ht',hb,ht'']

end LogRank.Masking
