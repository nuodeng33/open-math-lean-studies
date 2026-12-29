module

public import LogRank.SubtableSize

/-! Outside the two separate exceptional sets a cheap protocol yields a large exact patch of the original table. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Subtable

open Finset Matrix LogRankConjecture Relay
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def fails (f : X → Y → Bool) (m r c : ℕ) :=
  bad (pool f m (r+1) c)

omit [Fintype Y] in
theorem few_fails [Nonempty X] (f : X → Y → Bool) (r c : ℕ) :
    2^(width r c/32)*(fails f (width r c) r c).card <
      Fintype.card (Fin (width r c) → X) := by
  have hb := count_pool f (width r c) (r+1) c
  exact rare _ ((Nat.le_mul_of_pos_left _ (by decide : 0 < 2)).trans hb)
    (fun _ hp => depends hp) (room r c)

omit [Fintype Y] in
theorem safe {l : Fin m → X} {p : Reader X m} (hl : l ∉ fails f m r c)
    (hp : p ∈ pool f m (r+1) c) (he : ∀ i ∈ (univ : Finset (Fin m)), l i ∈ p l) :
    15*Fintype.card X ≤ 16*(p l).card :=
  le_of_not_gt (fun ht => hl (mem_filter.mpr
    ⟨mem_univ _,p,hp,fun i => he i (mem_univ _),ht⟩))

def Major (f : X → Y → Bool) (c : ℕ) :=
  ∃ (A : Finset X) (B : Finset Y), 15*Fintype.card X ≤ 16*A.card ∧
    15*Fintype.card Y ≤ 16*(B : Finset Y).card ∧ Relay.Patch f A B c

theorem sampled {l : Fin m → X} {e : Fin m → Y} (hr : (commMatrix f).rank ≤ r)
    (hl : l ∉ fails f m r c) (he : e ∉ fails (Function.swap f) m r c)
    (hc : Computes (fun i j => f (l i) (e j)) c) : Major f c := by
  obtain ⟨p,hp,q,hq,hx,hy,h⟩ := full (Nat.succ_le_succ hr) hc
  exact ⟨_,_,safe hl hp hx,safe he hq hy,h⟩

end LogRank.Subtable
