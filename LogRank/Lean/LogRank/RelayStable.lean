module

public import LogRank.RelayGap

/-! Both colors remain expensive on all but a strictly exponentially small fraction of the public shifts. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread BlockLift

theorem stable (D : Board (64*m)) (hm : 16 ≤ m) (hn : m*m ≤ n)
    [Fintype A] [Fintype B] {M : A → Word B → Bool}
    {l : Source n (TwistInput (64*m)) → A} {e : Target n (TwistInput (64*m)) → Word B}
    (he : ∀ x y, M (l x) (e y) = test (Slice.original D) n x y)
    (hr : (commMatrix M).rank ≤ 2^n) :
    ∃ E : Finset (Word B), 2^n*E.card < Fintype.card (Word B) ∧
      ∀ i ∉ E, Slice.Severe m (Periods.diff M i) := by
  let E := univ.filter fun i => ∃ (a : Bool) (d : ℕ),
    Covers (Periods.diff M i) a d ∧ 16*d < 2^(m*m)
  refine ⟨E,?_,fun i hi => severe fun a d h => le_of_not_gt
    (fun hd => hi (mem_filter.mpr ⟨mem_univ _,a,d,h,hd⟩))⟩
  have hv : ∀ i ∈ E, Periods.Seen (Periods.diff M i) n := by
    intro i hi
    obtain ⟨a,d,hc,hd⟩ := (mem_filter.mp hi).2
    exact (Periods.seen_iff _ _).mpr ⟨a,hc.mono
      ((show d ≤ 2^(m*m) by omega).trans (Nat.pow_le_pow_right (by decide) hn))⟩
  by_contra! hs
  obtain ⟨i,hi,ho⟩ := binary_copies he hr hs hv
  obtain ⟨a,d,hc,hd⟩ := (mem_filter.mp hi).2
  exact hd.not_ge (copied hm ho hc)

theorem quadratic (hm : 16 ≤ m) : m*m ≤ 2^(2*m-4) := by
  have h : m ≤ 2^(m-2) := by
    induction m,hm using Nat.le_induction with
    | base => decide
    | succ m h ih =>
      rw [show m+1-2 = m-2+1 by omega,pow_succ]
      omega
  exact (Nat.mul_le_mul h h).trans_eq (by rw [← pow_add,show m-2+(m-2) = 2*m-4 by omega])

end LogRank.Relay
