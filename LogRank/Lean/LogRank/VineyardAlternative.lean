module

public import LogRank.VineyardReadouts

/-! Protocol depth or a two-sided obstruction on an actual restriction. Each orientation prepares its own selection. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Vineyard

open Finset Real
open scoped Classical
open Matrix Compression LogRankConjecture
variable {X Y I J : Type} [Fintype X] [Fintype Y] [Fintype I] [Fintype J]
    {D n k : ℕ} {r δ θ : ℝ} {z : X → I → ℝ}



open Echo
variable {f : X → Y → Bool} {a : ℕ}

def Side (f : X → Y → Bool) (k n D a : ℕ) (θ : ℝ) : Prop :=
  ∃ (U : Finset X) (I : Type) (_ : Fintype I) (z : ↥U → I → ℝ) (S : Finset ↥U),
    Model f k n D θ U z S ∧ (Fintype.card X:ℝ) ≤ 2*fee k n D θ*S.card ∧
    Estimates z D (budget k) θ S ∧
    (∀ y ∉ exceptions f S, Bounds z D (budget k) θ S (reading f U y)) ∧
    ((exceptions f S).card:ℝ)*(stableRank f:ℝ)^a ≤ 2*fee k n D θ * Fintype.card Y ∧
    (4*fee k n D θ ≤ (2:ℝ)^a → 2*(exceptions f S).card ≤ Fintype.card Y)

theorem side (hf : Stable f 0 a) (hr : (commMatrix f).rank ≤ k)
    (hr' : 2 ≤ (bitMatrix f).rank)
    (hs : Scale (budget k) θ n) (ht : θ ≤ 1/8) (D : ℕ) :
    Side f k n D a θ := by
  let _ := hf.left
  let _ := hf.right
  obtain ⟨U,I,iI,u,V,h,hv,he,hb⟩ := from_rank f hr hs ht D
  have hc := h.count hf
  refine ⟨U,I,iI,u,V,h,hv,he,hb,hc,fun hd => ?_⟩
  have hl : 4*fee k n D θ ≤ (stableRank f:ℝ)^a :=
    hd.trans (pow_le_pow_left₀ (by norm_num)
      (by exact_mod_cast (hr'.trans (le_max_right 1 _))) a)
  have hg := (mul_le_mul_of_nonneg_left hl
    (Nat.cast_nonneg (α := ℝ) (exceptions f V).card)).trans hc
  have hp : 0 < fee k n D θ := by
    have hθ := hs.theta
    unfold fee allowance budget
    positivity
  have hh : 2*((exceptions f V).card:ℝ) ≤ Fintype.card Y := by
    apply le_of_mul_le_mul_left _ hp
    linarith only [hg]
  exact_mod_cast hh

theorem alternative (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ k)
    (hs : Scale (budget k) θ n) (ht : θ ≤ 1/8) (D a : ℕ) :
    detCommComplexity f ≤ cutoff k a ∨
    ∃ (U V : Type) (_ : Fintype U) (_ : Fintype V) (l : U ↪ X) (e : V ↪ Y),
      let g := fun i j => f (l i) (e j)
      Stable g 0 a ∧ 2 ≤ (commMatrix g).rank ∧ (commMatrix g).rank ≤ k ∧
      Side g k n D a θ ∧ Side (Function.swap g) k n D a θ := by
  by_cases hd : detCommComplexity f ≤ cutoff k a
  · exact .inl hd
  obtain ⟨U,V,iU,iV,l,e,h,hg⟩ := choose_stable hr (lt_of_not_ge hd)
  have hu := (rank_pullInputs f l e).trans hr
  exact .inr ⟨U,V,iU,iV,l,e,h,hg,hu,side h hu hg hs ht D,
    side h.swap (by rw [matrix_eq,swap_rank]; exact hu) (by rwa [swap_rank]) hs ht D⟩

end LogRank.Vineyard
