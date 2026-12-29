module

public import LogRank.AbundantStrip

/-! Amplification on a sparse subrectangle applies to the true rank, regardless of the rank of any edited table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

open SparsePhase

variable [Fintype X] [Fintype Y] {S U : Finset X} {T V : Finset Y} {w : Bool}

theorem amplify (hc : Core f s c S T) (hs : U ⊆ S) (ht : V ⊆ T)
    (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card)
    (ha : 0 < a) (hj : s+1 ≤ a*4^j) (hq : q+areaCost j+4 ≤ c) :
    U.card*V.card < 2*a*misses f U V w := by
  by_contra! he
  have hv : SparseAt (block f U V) w a := by
    unfold SparseAt
    rwa [count_inside,Fintype.card_coe,Fintype.card_coe]
  have hu := (hc.left.inherit hs hx (show q+0 ≤ c by omega)).nonempty.to_subtype
  have hw := (hc.right.inherit ht hy (show q+0 ≤ c by omega)).nonempty.to_subtype
  have hr : (bitMatrix (block f U V)).rank ≤ s :=
    (rank_pullInputs f (Subtype.val : ↥U → X) (Subtype.val : ↥V → Y)).trans hc.rank
  obtain ⟨A,B,hA,hB⟩ := finish hv hr ha hj
  exact no_patch hc hs ht hx hy hq ⟨A,B,w,hA,hB⟩

def Spread (f : X → Y → Bool) (S : Finset X) (T : Finset Y) (q t : ℕ) :=
  ∀ U ⊆ S, ∀ V ⊆ T, S.card ≤ 2^q*U.card → T.card ≤ 2^q*V.card →
    ∀ w, U.card*V.card ≤ t*misses f U V w

theorem direct (hc : Core f s c S T) (hq : q+4 ≤ c) : Spread f S T q s :=
  fun _ hs _ ht hx hy _ => (floor_error hc hs ht hx hy hq).le

theorem boosted (hc : Core f s c S T) (ha : 0 < a) (hj : s+1 ≤ a*4^j)
    (hq : q+areaCost j+4 ≤ c) : Spread f S T q (2*a) :=
  fun _ hs _ ht hx hy _ => (amplify hc hs ht hx hy ha hj hq).le

omit [Fintype X] [Fintype Y] in
theorem Spread.balance (hh : Spread f S T (q+(8*l+3)) t) (hs : U ⊆ S) (ht : V ⊆ T)
    (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card) :
    Balanced (block f U V) (2^(8*l)) t := by
  intro A B hA hB w
  rw [Fintype.card_coe] at hA hB
  have ha : U.card ≤ 2^(8*l+3)*(ambient A).card := by
    rw [stable_ambient_card,pow_add,Nat.mul_comm (2^(8*l))]
    exact hA
  have hb : V.card ≤ 2^(8*l+3)*(ambient B).card := by
    rw [stable_ambient_card]
    exact hB.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) (by omega)))
  have he := hh _ ((Sparse.ambient_subset A).trans hs) _ ((Sparse.ambient_subset B).trans ht)
    (chain hx ha) (chain hy hb) w
  rwa [SignTest.miss_ambient,stable_ambient_card,stable_ambient_card] at he

end LogRank.Abundant
