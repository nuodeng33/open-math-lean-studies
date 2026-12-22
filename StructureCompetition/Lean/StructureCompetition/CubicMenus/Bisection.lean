module

public import Mathlib.Data.Nat.Log
public import Mathlib.Data.Finset.Max

/-!
# Integer binary searches with a comparison count

One oracle call selects a half interval. The result pairs the chosen
integer with the number of calls on that execution path.
-/
@[expose] public section

namespace StructureCompetition.CubicMenus

def bisect (test : ℕ → Bool) : ℕ → ℕ → ℕ → ℕ × ℕ
  | 0, lo, _ => (lo,0)
  | d+1, lo, hi =>
      if lo < hi then
        let mid := (lo+hi+1)/2
        let next := if test mid then bisect test d mid hi else bisect test d lo (mid-1)
        (next.1,next.2+1)
      else (lo,0)

def lastTrue (test : ℕ → Bool) (lo hi : ℕ) : ℕ × ℕ :=
  bisect test (Nat.clog 2 (hi-lo+1)) lo hi

variable {test : ℕ → Bool} {d lo hi : ℕ}

lemma bisect_count (test : ℕ → Bool) (d lo hi : ℕ) :
    (bisect test d lo hi).2 ≤ d := by
  induction d generalizing lo hi with
  | zero => simp [bisect]
  | succ d ih =>
    rw [bisect]
    split
    · dsimp only
      split <;> exact Nat.succ_le_succ (ih _ _)
    · exact Nat.zero_le _

theorem bisect_correct (h : lo ≤ hi) (hf : hi-lo < 2^d)
    (hlo : test lo = true)
    (hanti : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → test j = true → test i = true) :
    let p := (bisect test d lo hi).1
    lo ≤ p ∧ p ≤ hi ∧ test p = true ∧
    ∀ j, lo ≤ j → j ≤ hi → test j = true → j ≤ p := by
  induction d generalizing lo hi with
  | zero =>
    simp only [pow_zero] at hf
    simp only [bisect]
    exact ⟨le_rfl,h,hlo,fun _ _ _ _ => by omega⟩
  | succ d ih =>
    rw [bisect]
    split
    next hlt =>
      dsimp only
      rw [pow_succ] at hf
      let mid := (lo+hi+1)/2
      have hm : lo < mid ∧ mid ≤ hi := by unfold mid; omega
      split
      next hm' =>
        obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (lo := mid) hm.2 (by unfold mid; omega) hm'
          (fun i j hmi => hanti i j (hm.1.le.trans hmi))
        refine ⟨hm.1.le.trans h₁,h₂,h₃,?_⟩
        intro j hlj hj ht
        rcases le_total mid j with h|h
        · exact h₄ j h hj ht
        · exact h.trans h₁
      next hm' =>
        have hmh : mid-1 ≤ hi := by omega
        obtain ⟨h₁,h₂,h₃,h₄⟩ := ih (hi := mid-1) (lo := lo) (by omega)
          (by unfold mid; omega) hlo
          (fun i j hi hj hj' => hanti i j hi hj (hj'.trans hmh))
        refine ⟨h₁,h₂.trans hmh,h₃,?_⟩
        intro j hlj hj ht
        have hlt : j < mid := lt_of_not_ge fun h => hm' (hanti mid j hm.1.le h hj ht)
        exact h₄ j hlj (by omega) ht
    next =>
      exact ⟨le_rfl,h,hlo,fun _ _ _ _ => by omega⟩

theorem lastTrue_correct (h : lo ≤ hi) (hlo : test lo = true)
    (hanti : ∀ i j, lo ≤ i → i ≤ j → j ≤ hi → test j = true → test i = true) :
    let r := lastTrue test lo hi
    lo ≤ r.1 ∧ r.1 ≤ hi ∧ test r.1 = true ∧
    (∀ j, lo ≤ j → j ≤ hi → test j = true → j ≤ r.1) ∧
      r.2 ≤ Nat.clog 2 (hi-lo+1) := by
  have hf := Nat.le_pow_clog (b := 2) (by decide) (hi-lo+1)
  obtain ⟨hl,hr,ht,hm⟩ := bisect_correct h (Nat.lt_of_succ_le hf) hlo hanti
  exact ⟨hl,hr,ht,hm,bisect_count _ _ _ _⟩

end StructureCompetition.CubicMenus
