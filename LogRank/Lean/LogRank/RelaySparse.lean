module

public import LogRank.RelayCopies

/-! One change call per execution even if the low-cost indices are exponentially rare. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {M : A → B → Bool}
  {l : Left m t q Y → A} {e : Right m t q X → B} {T : I → B → B} {S : Finset I}

theorem outside_bad [Fintype I] [Nonempty I] {E : Finset I}
    (hs : Fintype.card I ≤ 2^d * S.card) (hd : d < m)
    (he : 2^m * E.card ≤ Fintype.card I) :
    ∃ i ∈ S, i ∉ E := by
  by_contra! hn
  have h : S.card ≤ E.card := card_le_card hn
  have hp := Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hs)
  exact ((Nat.mul_lt_mul_of_pos_right (Nat.pow_lt_pow_right (by decide : 1 < 2) hd) hp).trans_le
    (Nat.mul_le_mul_left _ h)).not_ge (he.trans hs)

theorem Copies.computes [Fintype X] [Fintype Y] (h : Copies f M) (hc : Computes M c) :
    ∃ (R : Finset X) (C : Finset Y), 15*Fintype.card X ≤ 16*R.card ∧
      15*Fintype.card Y ≤ 16*C.card ∧ Computes (fun (i : R) (j : C) => f i j) c := by
  obtain ⟨R,C,hr,hs,a,b,p,he⟩ := h
  refine ⟨R,C,hr,hs,?_⟩
  have hp := Periods.post (hc.swap.pullInputs b a) p
  simpa only [Function.swap,he,Bool.xor_assoc,Bool.xor_self,Bool.xor_false] using hp

variable [Fintype I] [Nonempty I] [Fintype B]

theorem sparse_typical (ht : Switchboard.Common T) (hr : Realizes f M l e)
    (hq : 64*(b+2) < q) (hs : 4194304*(b+1) ≤ t) (hb : ∀ v, Covers M v (2^b))
    (hd : Fintype.card I ≤ 2^d * S.card) (hm : d < m)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) M) c) : Typical f c := by
  obtain ⟨D⟩ := tiles hb
  intro U V _ _ _ _ u v
  obtain ⟨E,hE,hg⟩ := copies ht hr hq hs D u v
  obtain ⟨i,hi,he⟩ := outside_bad hd hm hE
  exact (hg i he).computes (hc i hi)

theorem sparse [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    (ht : Switchboard.Common T) (hr : Realizes f M l e)
    (hq : 64*(b+2) < q) (hs : 4194304*(b+1) ≤ t) (hb : Computes M b)
    (hd : Fintype.card I ≤ 2^d * S.card) (hm : d < m)
    (hc : ∀ i ∈ S, Computes (Translates.change (T i) M) c) :
    detCommComplexity f ≤ 4*height (commMatrix f).rank + c :=
  (sparse_typical ht hr hq hs hb.covers hd hm hc).protocol.cost_le

end LogRank.Relay
