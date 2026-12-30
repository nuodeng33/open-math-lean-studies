import KSFinalAdOptimum
import KSFinalSfPrice

namespace KSFinal
noncomputable section
namespace BatchCost
open AdditiveCost Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical
variable {a : ℕ} {ι : Type}

def realizes (a : ℕ) (g : Value a) (c : ℝ) :=
  ∃ S n, Build a S n ∧ signal a S=g ∧ (n:ℝ)=c

theorem whole (a : ℕ) : AdditiveCost.System (realizes a) where
  empty := ⟨0,0,.nil,signal_zero _,Nat.cast_zero⟩
  plus := by
    rintro _ _ _ _ ⟨S,n,hS,rfl,rfl⟩ ⟨T,m,hT,rfl,rfl⟩
    exact ⟨_,_,hS.add hT,signal_add _ _ _,Nat.cast_add _ _⟩
  full := by
    intro g
    obtain ⟨S,n,t,h,he,_⟩ := solve g
    exact ⟨(n:ℝ),S,n,h,he,rfl⟩

theorem nonnegative (a : ℕ) (g : Value a) (c : ℝ) (h : realizes a g c) : 0≤c := by
  obtain ⟨_,n,_,_,rfl⟩ := h
  exact Nat.cast_nonneg _

theorem realize_word {S : Word} {n : ℕ} (h : Build a S n) (c : ℝ) :
    realizes a (signal a S) c ↔ ∃ m : ℕ, Build a S m ∧ (m:ℝ)=c := by
  constructor
  · rintro ⟨T,m,hT,he,hm⟩
    exact ⟨m,same_signal h.live_all h.makes hT he,hm⟩
  rintro ⟨m,hm,rfl⟩
  exact ⟨S,m,hm,rfl,rfl⟩

variable (S : ι→Word)

def merge (I : Multiset ι) : Word := (I.map S).sum

theorem merge_add (I J : Multiset ι) : merge S (I+J)=merge S I+merge S J := by
  simp [merge]

theorem merge_signal (a : ℕ) (I : Multiset ι) :
    signal a (merge S I)=requests (fun i => signal a (S i)) I := by
  induction I using Multiset.induction_on with
  | empty => simp [merge,requests,signal_zero]
  | @cons i I ih =>
    rw [← Multiset.singleton_add,merge_add,requests_add,signal_add,ih]
    simp [merge,requests]

theorem merge_build (h : ∀ i,∃ n,Build a (S i) n) (I : Multiset ι) :
    ∃ n,Build a (merge S I) n := by
  induction I using Multiset.induction_on with
  | empty => exact ⟨0,by rw [merge,Multiset.map_zero,Multiset.sum_zero];exact .nil⟩
  | @cons i I ih =>
    obtain ⟨n,hn⟩ := h i
    obtain ⟨m,hm⟩ := ih
    rw [← Multiset.singleton_add,merge_add]
    exact ⟨n+m,by simpa [merge] using hn.add hm⟩

end BatchCost
end
end KSFinal
