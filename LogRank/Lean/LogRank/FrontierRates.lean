module

public import LogRank.FrontierPeel

/-! Covering uses only two slots per unit of inverse density at each binary scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Frontier

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Sample
variable {a j s u v N L D : ℕ}


variable {P : I → Finset X → Prop} {K : I → ℕ}

theorem Offers.cover (ho : Offers P K) (S : Finset X) (h : S.card < 2^t) :
    ∃ F : I → Finset (Finset X),
      (∀ i, (F i).card ≤ K i*(2*t) ∧ ∀ T ∈ F i, P i T) ∧
      ∀ x ∈ S, ∃ i, ∃ T ∈ F i, x ∈ T := by
  induction t generalizing S with
  | zero =>
    have : S = ∅ := card_eq_zero.mp (by simpa using h)
    exact ⟨fun _ => ∅,by simp,by simp [this]⟩
  | succ t ih =>
    obtain ⟨R,_,hr,F,hf,hx⟩ := ho.phase S (Nat.two_pow_pos t)
    obtain ⟨G,hg,hy⟩ := ih R hr
    refine ⟨fun i => G i ∪ F i,fun i => ⟨?_,fun T ht => ?_⟩,fun x hu => ?_⟩
    · have hs : (F i).card ≤ K i*2 := by
        apply Nat.le_of_mul_le_mul_left _ (Nat.two_pow_pos t)
        apply (hf i).1.trans
        rw [mul_left_comm]
        rw [pow_succ] at h
        exact Nat.mul_le_mul_left _ h.le
      rw [Nat.mul_succ,mul_add]
      exact (card_union_le _ _).trans (Nat.add_le_add (hg i).1 hs)
    · exact (mem_union.mp ht).elim ((hg i).2 _) ((hf i).2 _)
    rcases hx x hu with hh|⟨i,T,ht,hm⟩
    · obtain ⟨i,T,ht,hm⟩ := hy _ hh
      exact ⟨i,T,mem_union_left _ ht,hm⟩
    exact ⟨i,T,mem_union_right _ ht,hm⟩

end LogRank.Frontier
