module

public import LogRank.PairedSampleIndex

/-! All sampled sizes in the admissible range obey the same exceptional-set estimate. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.PairedSample

open Finset Matrix LogRankConjecture
open scoped Classical
open Tally
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {N a p u g s : ℕ}

variable [Fintype Z] {f : X → Y → Bool} {l : Z → X} {e : Z → Y}
    {c : Bool}

def Short (f : X → Y → Bool) (l : Z → X) (e : Z → Y) (r : ℕ)
    (w : Fin (2^a) → Z) :=
  ∃ (n m : ℕ), Size a r n m ∧ ∃ i : Fin m ↪ Fin (2^a),
    Computes (sample f l e (w ∘ i)) n

def cheap (f : X → Y → Bool) (l : Z → X) (e : Z → Y) (r a : ℕ) :=
  univ.filter (Short (a := a) f l e r)

variable [Fintype X] [Fintype Y] [Nonempty Z]

theorem short_rare (hr : (commMatrix f).rank ≤ r) (h : SparsePairs f l e c a) :
    4*(cheap f l e r a).card < Fintype.card Z^(2^a) := by
  let P (x : Nested.Index a) (w : Fin x.2.2.val → Z) :=
    Size a r x.1.val x.2.2.val ∧ Computes (sample f l e w) x.1.val
  have he : cheap f l e r a ⊆ faults Z a P := by
    intro w j
    obtain ⟨n,m,q,i,he⟩ := (mem_filter.mp j).2
    have hx := q.sample.trans (Nat.pow_le_pow_right (by decide : 0 < 2) q.hi)
    apply into_faults
    exact ⟨⟨⟨n,Nat.lt_succ_of_le q.hi⟩,0,⟨m,Nat.lt_succ_of_le hx⟩⟩,i,q,he⟩
  apply (Nat.mul_le_mul_left _ (card_le_card he)).trans_lt
  apply all_lists
  intro x W hw hv
  obtain ⟨z,hz⟩ := (Nested.start_trace hw).alive
  exact stop hr (hv z hz).1 h hw fun y hy => (hv y hy).2

end LogRank.PairedSample
