import KSFinalCuShave
import Mathlib.Order.Interval.Finset.Nat

namespace KSFinal
namespace CarrierUnion

open Finset

variable {I : Type*} [DecidableEq I] [Fintype I] {S : I → Set ℤ} {N : ℕ}

def Cheap (S : I → Set ℤ) (b : I → ℕ) (m : ℤ) (L : ℕ) :=
  ∃ c, c ≤ b ∧ Use (Allow S) c m ∧ size c ≤ L

theorem shorten (bd : ∀ i x, x ∈ S i → x.natAbs ≤ N)
    (k : ℕ) (b : I → ℕ) (m : ℤ) (e : k = size b)
    (w : Use (Allow S) b m) (h : 0 ≤ m) (l : m ≤ N) :
    ∃ s : Finset ℕ, s ⊆ Icc 1 N ∧ Cheap S b m s.card ∧
       ∀ i ∈ s, Cheap S b (i:ℤ) s.card := by
  induction k using Nat.strong_induction_on generalizing b m with
  | ind k ih =>
    by_cases z : m = 0
    · subst m
      exact ⟨∅,empty_subset _,⟨0,fun _ => Nat.zero_le _,.nil,by simp [size]⟩,
        fun _ h => (notMem_empty _ h).elim⟩
    obtain ⟨n,c,lo,hi,cb,less,v,plus⟩ := descend bd w (by omega) l
    obtain ⟨s,ss,cost,old⟩ := ih (size c) (by omega) c n rfl v lo hi
    have liftOld {x : ℤ} (q : Cheap S c x s.card) {j : ℕ} (p : s.card ≤ j) :
        Cheap S b x j := by
      obtain ⟨d,f,r,pd⟩ := q
      exact ⟨d,f.trans cb,r,pd.trans p⟩
    have back := Int.toNat_of_nonneg h
    by_cases found : m.toNat ∈ s
    · refine ⟨s,ss,?_,fun i u => liftOld (old i u) le_rfl⟩
      rw [← back]
      exact liftOld (old _ found) le_rfl
    obtain ⟨d,dc,q,qd⟩ := cost
    obtain ⟨t,tb,r,p⟩ := plus d dc q
    have f : Cheap S b m (insert m.toNat s).card :=
      ⟨t,tb,r,by rw [card_insert_of_notMem found,p]; omega⟩
    refine ⟨insert m.toNat s,insert_subset (mem_Icc.mpr ⟨by omega,by omega⟩) ss,f,?_⟩
    intro i u
    rcases mem_insert.mp u with rfl|u
    · rwa [back]
    exact liftOld (old _ u) (card_le_card (subset_insert _ _))

/-- A uniform bound on every minimal budget, for signed scalar data.
Unbounded repetition is allowed. -/
theorem bounded (bd : ∀ i x, x ∈ S i → x.natAbs ≤ N)
    {b : I → ℕ} {m : ℤ} (h : 0 ≤ m) (l : m ≤ N)
    (p : Minimal (fun c => Use (Allow S) c m) b) : size b ≤ N := by
  obtain ⟨s,ss,⟨c,cb,q,qc⟩,_⟩ := shorten bd _ b m rfl p.1 h l
  have := (size_le (p.2 q cb)).trans (qc.trans (card_le_card ss))
  simpa using this

end CarrierUnion
end KSFinal
