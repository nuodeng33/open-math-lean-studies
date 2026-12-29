module

public import LogRank.SwapBasisRead

/-! Choose all data independently of the anchor and its maps. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype I] [Fintype J] {a : X → I → ℝ} {g : X → J → ℝ}
  {x : X} {D : J → Matrix I I ℝ}

theorem build (ha : ∀ x, a x ⬝ᵥ a x = 1) (hg : ∀ x, g x ⬝ᵥ g x = 1)
    (hi : Fintype.card I ≤ 2^h) (hj : Fintype.card J ≤ 2^h)
    (hk : 0 < k) (n : ℕ) :
    ∃ (U : Type) (_ : Fintype U) (p q : X → U → ℝ),
      Record a g (h+1) (rate k) ((2^h+1)^(slots h k+1)) n p q := by
  have hs : (1:ℝ) ≤ (h:ℝ) + 1 := by simp
  induction n with
  | zero =>
    obtain ⟨Z,_,u,w,V,H⟩ := copies hs ha (slots h k)
    refine ⟨_,inferInstance,_,_, beginAt (H.gain hs ha (rate_slots hk h)) ?_⟩
    rw [H.size]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hi _) _
  | succ n ih =>
    obtain ⟨U,_,p,q,H⟩ := ih
    obtain ⟨Z,_,u,w,V,G⟩ := copies hs hg (slots h k)
    refine ⟨_,inferInstance,_,_,H.more (G.gain hs hg (rate_slots hk h))
      (by positivity) (rate_ok hk).1 ?_⟩
    rw [G.size]
    exact Nat.pow_le_pow_left (Nat.add_le_add_right hj _) _

theorem width (h k : ℕ) :
    ((2^h+1)^(slots h k+1))^(h+1) ≤ 2^bits h k := by
  have h₀ : 0 < 2^h := by positivity
  have h₁ : 2^h+1 ≤ 2^(h+1) := by rw [pow_succ]; omega
  unfold bits
  rw [pow_mul,pow_mul]
  exact Nat.pow_le_pow_left (Nat.pow_le_pow_left h₁ _) _

end LogRank.SwapBasis
