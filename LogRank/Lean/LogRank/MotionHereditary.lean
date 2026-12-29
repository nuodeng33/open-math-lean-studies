module

public import LogRank.MotionRectangle

/-! A bit protocol from rectangles on all pullbacks, including repeated and empty input sets. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}


variable {g : X → Y → Bool}

def Every (g : X → Y → Bool) (d : ℕ) :=
  ∀ (I J : Type) [Fintype I] [Fintype J] (l : I → X) (r : J → Y)
    (A : Finset I) (T : Finset J), A.Nonempty → T.Nonempty →
      Block (fun i j => g (l i) (r j)) A T d

theorem Every.pull (h : Every g d) (l : Z → X) (a : Q → Y) :
    Every (fun i j => g (l i) (a j)) d :=
  fun I J _ _ p q => h I J (l ∘ p) (a ∘ q)

theorem Every.swap (h : Every g d) : Every (Function.swap g) d := by
  intro I J _ _ p q A T ha ht
  obtain ⟨U,hu,V,hv,hx,hy,b,hb⟩ := h J I q p T A ht ha
  exact ⟨V,hv,U,hu,hy,hx,b,fun i hi j hj => hb _ hj _ hi⟩

variable [Fintype X] [Fintype Y]

theorem Every.half (h : Every g d) :
    Direction g (((bitMatrix g).rank+1)/2) (2^d) := by
  apply direction_of_mono_blocks
  intro A T
  by_cases ha : A.Nonempty
  · by_cases ht : T.Nonempty
    · exact h X Y id id A T ha ht
    exact ⟨A,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
      Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),false,
      fun _ _ y hy => (ht ⟨y,hy⟩).elim⟩
  exact ⟨A,Subset.rfl,T,Subset.rfl,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),
    Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),false,
    fun x hx => (ha ⟨x,hx⟩).elim⟩

theorem Every.limited (h : Every g d) (k : ℕ)
    (hx : Fintype.card X ≤ 2^r) (hy : Fintype.card Y ≤ 2^r)
    (hr : (bitMatrix g).rank ≤ 2^k+1) : Computes g (k*(d+height r)+3) := by
  induction k generalizing X Y with
  | zero =>
    apply (computes_rank_succ _).weaken
    simp only [pow_zero,zero_mul,zero_add] at *
    omega
  | succ k ih =>
    have hh : ((bitMatrix g).rank+1)/2 ≤ 2^k+1 := by rw [pow_succ] at hr;omega
    rw [Nat.succ_mul,Nat.add_comm (k*_),Nat.add_assoc]
    rcases h.half with he|he
    · refine he.compute (Nat.two_pow_pos _) (few hx) (select_cost r d) g fun S hS => ?_
      exact ih (h.pull (Subtype.val : ↥S → X) id) (by
        rw [Fintype.card_coe];exact (card_le_univ _).trans hx) hy (Nat.le_trans hS hh)
    apply Computes.swap (f := Function.swap g)
    refine he.compute (Nat.two_pow_pos _) (few hy) (select_cost r d) _ fun S hS => ?_
    exact ih (h.swap.pull (Subtype.val : ↥S → Y) id) (by
      rw [Fintype.card_coe];exact (card_le_univ _).trans hy) hx (Nat.le_trans hS hh)

theorem Every.protocol (h : Every g d) (hr : (bitMatrix g).rank ≤ r) :
    Computes g (height r*(d+height r)+3) := by
  obtain ⟨i,j,hi,hj,l,a,_,_,_,hg,_,comp,_⟩ := finite_reduction g
  have he := Nat.pow_le_pow_right (by decide : 0 < 2) hr
  exact (comp _).mp ((h.pull l a).limited (height r) (by simpa using hi.trans he)
    (by simpa using hj.trans he) (hg.le.trans
      (hr.trans ((lt_two_height r).le.trans (Nat.le_succ _)))))

end LogRank.Motion
