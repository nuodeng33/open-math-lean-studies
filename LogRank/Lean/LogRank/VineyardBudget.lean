module

public import LogRank.VineyardCosts

/-! An exposed support is large. A rank loss of k bounds its normalized Gram energy by 32/k. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



variable {M : Matrix X I ℝ} {G : X → X → ℝ} {S B : Finset X}

private theorem price {N b g t : ℝ} (hr : 0 < r) (hn : 0 < N)
    (hg : 0 ≤ g) (ht : 1 ≤ t)
    (h : 2*N^2*t + r^2*g ≤ 16*r*N*b) :
    N*t ≤ 8*r*b ∧ g*t ≤ 32*b^2 := by
  have ht' : 0 ≤ t := by linarith only [ht]
  constructor
  · apply le_of_mul_le_mul_left _ hn
    linarith only [h,mul_nonneg (sq_nonneg r) hg]
  have hn' : 0 ≤ 2*N^2*t + r^2*g := by positivity
  have hh := pow_le_pow_left₀ hn' h 2
  apply le_of_mul_le_mul_left _ (show 0 < r^2*N^2 by positivity)
  linarith only [hh,sq_nonneg (2*N^2*t - r^2*g)]

omit [Fintype I] in
theorem Best.loss [Nonempty X] (hs : Best M G r S) (hr : 0 < r)
    (hb : B ⊆ S) (hd : scanRank M (S \ B) < scanRank M S) :
    (Fintype.card X:ℝ) * ((scanRank M S:ℝ) - scanRank M (S \ B)) ≤ 8*r*B.card ∧
    cost G B * ((scanRank M S:ℝ) - scanRank M (S \ B)) ≤ 32*(B.card:ℝ)^2 := by
  refine price hr (by positivity) (cost_nn G B) ?_ (hs.pay hb)
  rw [le_sub_iff_add_le,add_comm]
  exact_mod_cast hd

omit [Fintype I] in
theorem Best.support [Nonempty X] (hs : Best M G r S) (hr : 0 < r)
    (hb : B ⊆ S) (he : Exposes M S B) :
    (Fintype.card X:ℝ) ≤ 8*r*B.card ∧ cost G B ≤ 32*(B.card:ℝ)^2 := by
  have hd : 1 ≤ (scanRank M S:ℝ) - scanRank M (S \ B) := by
    rw [le_sub_iff_add_le,add_comm]
    exact_mod_cast he.decrease
  obtain ⟨h,h'⟩ := hs.loss hr hb he.decrease
  exact ⟨(le_mul_of_one_le_right (by positivity) hd).trans h,
    (le_mul_of_one_le_right (cost_nn G B) hd).trans h'⟩

end LogRank.Vineyard
