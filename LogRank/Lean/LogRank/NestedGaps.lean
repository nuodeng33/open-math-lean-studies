module

public import LogRank.NestedBoard

/-! Witness the two different menu thresholds simultaneously for all sublists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Nested

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

open BlockLift StructureCompetition

variable {F : Fin r ⊕ Fin m → Fin r ⊕ Fin m → Bool}

theorem Certified.both (h : Certified F n d) (hk : 0 < k) (ht : k < r) (hz : k*d < m)
    (c : Bool) : SwitchGap F c k := by
  cases c with
  | false => exact h.zeros.gap hk hz
  | true => exact h.ones.gap hk (by simpa using ht)

theorem Certified.transition (h : Certified F n d) [Finite I] [Nonempty I]
    {S : I → Set ℝ} {A : Set ℝ} {δ : ℝ} (obs : MenuObservation F true S A δ)
    (hd : δ < 1/4) (hk : 0 < k) :
    W S A k ≤ 1/2 ↔ r ≤ k :=
  (obs.half hk hd).symm.trans (h.cover k)

theorem Certified.zero (h : Certified F n d) (hm : 2^n ≤ 2*m) (hd : d < 2^b)
    (h₁ : b+1 ≤ n) :
    SwitchGap F false (2^(n-(b+1))) := by
  apply h.zeros.gap (Nat.two_pow_pos _)
  have hh : 2^(n-(b+1))*d*2 < 2^n := by
    rw [mul_assoc,← Nat.sub_add_cancel h₁, Nat.add_sub_cancel,pow_add]
    exact Nat.mul_lt_mul_of_pos_left
      (by rw [pow_succ];omega) (Nat.two_pow_pos _)
  omega

/-- At any size in the upper part of a dyadic interval, the paired
zero cells require nearly as many bits to cover as the entire input. -/
theorem competition {K : Kit a (ground a)} (h : Uniform K)
    (q : Shape a (ground a) n r m) (e : Fin m ↪ Fin (2^a))
    (hr : 4*r ≤ 2^n) :
    detCommComplexity (block K q.low e) = n+1 ∧
    SwitchGap (block K q.low e) false (2^(n-(base a+1))) ∧
    (∀ k, 0 < k → k < r → SwitchGap (block K q.low e) true k) := by
  have ht := h q e
  have hl : 2^base a ≤ r := q.low
  have hp : 0 < 2^base a := by positivity
  have hb : base a+1 ≤ n :=
    (pow_le_pow_iff_right₀ (by decide : (1:ℕ) < 2)).mp (by
      rw [pow_succ]
      omega)
  have hd : limit (ground a) a < 2^base a := Nat.div_lt_self hp (by omega)
  have hm := q.high
  exact ⟨ht.depth,ht.zero (by omega) hd hb,
    fun _ hk hs => ht.ones.gap hk (by simpa using hs)⟩

end LogRank.Nested
