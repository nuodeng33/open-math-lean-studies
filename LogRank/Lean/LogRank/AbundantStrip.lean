module

public import LogRank.AbundantClasses

/-! On the two rigid input sets every large rectangle pays for each answer, including after rank-based thinning. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

open SignTest

variable [Fintype X] [Fintype Y] {S U : Finset X} {T V : Finset Y} {w : Bool}

theorem floor_error (hc : Core f s c S T) (hs : U ⊆ S) (ht : V ⊆ T)
    (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card) (hq : q+4 ≤ c) :
    U.card*V.card < s*misses f U V w := by
  have hr := hc.high
  have hu := hc.left.inherit hs hx hq
  have hv := hc.right.inherit ht hy hq
  have hd : (s+(target U V w).rank)/2 ≤ (s+1)/2 :=
    Nat.div_le_div_right (Nat.add_le_add_left (rank_target U V w) s)
  by_contra! he
  rcases Greedy.strip_of_edits U V (target U V w) (by omega : 0 < s) hc.rank
    (by omega : 4*1 ≤ s) (by rw [one_mul];exact he) with h|h
  · obtain ⟨A,ha,hw,hthin⟩ := h
    exact hu ⟨A,ha,hw.trans (Nat.mul_le_mul_right _ (by decide)),hthin.mono hd⟩
  obtain ⟨B,hb,hw,hthin⟩ := h
  exact hv ⟨B,hb,hw,hthin.mono hd⟩

theorem chain {m n : ℕ} (hx : m ≤ 2^a*n) (hy : n ≤ 2^b*r) : m ≤ 2^(a+b)*r := by
  rw [pow_add,mul_assoc]
  exact hx.trans (Nat.mul_le_mul_left _ hy)

theorem no_patch (hc : Core f s c S T) (hs : U ⊆ S) (ht : V ⊆ T)
    (hx : S.card ≤ 2^q*U.card) (hy : T.card ≤ 2^q*V.card) (hq : q+k+4 ≤ c) :
    ¬ SignTest.Patch (block f U V) s k := by
  intro hh
  obtain ⟨A,ha,B,hb,w,hv,he⟩ := SignTest.inside (f := f) (A := U) (D := V) hh
  have hp := card_pos.mpr (hc.left.inherit hs hx (show q+0 ≤ c by omega)).nonempty
  have hr := card_pos.mpr (hc.right.inherit ht hy (show q+0 ≤ c by omega)).nonempty
  have hx' := SignTest.side hr hv (card_le_card hb)
  have hy' := SignTest.side hp
    (show V.card*U.card ≤ 2^k*(B.card*A.card) by
      rwa [Nat.mul_comm V.card,Nat.mul_comm B.card]) (card_le_card ha)
  exact (floor_error (w := w) hc (ha.trans hs) (hb.trans ht)
    (chain hx hx') (chain hy hy') hq).not_ge he

end LogRank.Abundant
