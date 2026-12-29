import PairsPade

noncomputable section
namespace RootBudget
open Polynomial
variable {K : Type} [Field K]
variable {n m : ℕ} {a b c : K[X]}

def OneFits (K : Type) [Field K] (n m : ℕ) : Prop :=
  ∃ a b : K[X], SameRoot n a b ∧ a.natDegree ≤ m ∧ b.natDegree ≤ m

def TwoFit (K : Type) [Field K] (n m : ℕ) : Prop :=
  ∃ a b c : K[X], Both n a b c ∧ a.natDegree ≤ m ∧ b.natDegree ≤ m ∧ c.natDegree ≤ m

theorem turn (h : SameRoot n a b) : Both n ((1+X)*b) a b := by
  refine ⟨⟨?_,?_,?_⟩,h,by rw [sub_self]; exact dvd_zero _⟩
  · rw [eval_mul,eval_add,eval_one,eval_X,add_zero,one_mul,h.1]
  · rw [h.1];exact h.2.1
  · obtain ⟨q,hq⟩ := h.2.2
    refine ⟨-(1+X)*q,?_⟩
    calc
      _ = -(1+X) * (a^2 - (1+X)*b^2) := by ring
      _ = _ := by rw [hq]; ring

theorem singleCost (K : Type) [Field K] [NeZero (2:K)] (hn : 1 ≤ n) :
    OneFits K n m ↔ n ≤ 2*m+1 := by
  constructor
  · rintro ⟨a,b,h,h1,h2⟩
    exact oneLimit h h1 h2
  · intro h
    obtain ⟨d,rfl⟩ := Nat.exists_eq_add_of_le hn
    rw [add_comm 1 d] at *
    obtain ⟨hu,hv⟩ := boundPair K d
    exact ⟨_,_,actualRoot K d,by omega,by omega⟩

theorem sharedCost (K : Type) [Field K] [NeZero (2:K)] (hn : 2 ≤ n) :
    TwoFit K n m ↔ n ≤ 2*m := by
  constructor
  · rintro ⟨a,b,c,h,h1,h2,h3⟩
    exact bothLimit h h1 h2 h3 hn
  · intro h
    cases n with
    | zero => omega
    | succ d =>
      obtain ⟨hu,hv⟩ := boundPair K d
      have hw := natDegree_mul_le (p := (1+X:K[X])) (q := bot K (d+1))
      rw [polyDegree] at hw
      exact ⟨_,_,_,turn (actualRoot K d),by omega,by omega,by omega⟩


end RootBudget
