module

public import LogRank.SwapBasisMark

/-! A protocol under the two-alphabet test on restrictions in either orientation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.SwapBasis

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Real BlockTilt BlockQuad BlockComm ColumnCost
variable {s t l ρ : ℝ}

variable [Fintype X] [Fintype Y] {f : X → Y → Bool}

def Pass (f : X → Y → Bool) (h k q : ℕ) :=
  ∃ (I : Type) (_ : Fintype I) (J : Type) (_ : Fintype J)
      (a : X → I → ℝ) (B : Y → I → ℝ) (g : X → J → ℝ),
    Labels f a B h ∧ (∀ i, g i ⬝ᵥ g i = 1) ∧ Fintype.card J ≤ 2^h ∧
      Fintype.card X ≤ 2^q*(univ.filter fun x => Ready a g x k).card

theorem Pass.pay (ha : Pass f h k q) (hk : 0 < k) :
    Portfolio f (q+1) 8 (bits h k) := by
  obtain ⟨I,_,J,_,a,B,g,H,hu,hj,hg⟩ := ha
  obtain ⟨Z,_,p,b,hp⟩ := build H.unit hu H.card hj hk h
  apply portfolio hp.unit (hp.size.trans (width h k))
  let T := univ.filter fun x => Ready a g x k
  let g (x : X) := (univ.filter fun y => ∃ w, Works f p x y w).card
  have hh : T.card * Fintype.card Y ≤ 2*∑ x, g x := by
    rw [← smul_eq_mul,← sum_const, mul_sum]
    apply le_trans _ (sum_le_sum_of_subset (subset_univ T))
    exact sum_le_sum fun x hx => good_columns H hk hp (mem_filter.mp hx).2
  refine (Nat.mul_le_mul_right _ hg).trans ?_
  rw [mul_assoc,pow_succ,mul_assoc]
  exact Nat.mul_le_mul_left _ hh


theorem Pass.small (ha : Pass f h k q) (hk : 0 < k) (r : ℕ) :
    Small f (8*time r h k q) (2*(r+1)) := by
  refine ⟨q+1,8,bits h k,height r+q+4,by decide,by omega,?_,?_,ha.pay hk⟩
  · rw [pow_succ']
    exact Nat.mul_le_mul_left _ ((lt_two_height r).trans_le
      (Nat.pow_le_pow_right (by decide) (by omega)))
  exact Nat.le_mul_of_pos_left _ (by decide : 0 < 8)

def Everywhere (f : X → Y → Bool) (h k q : ℕ) : Prop :=
  ∀ {I J : Type} [Fintype I] [Fintype J] [Nonempty I] [Nonempty J]
    (l : I ↪ X) (e : J ↪ Y), let g := fun i j => f (l i) (e j)
    Pass g h k q ∨ Pass (Function.swap g) h k q

theorem protocol (hr : (commMatrix f).rank ≤ r) (hk : 0 < k)
    (ha : Everywhere f h k q) : detCommComplexity f ≤ bound r h k q :=
  ColumnCost.protocol hr (Nat.succ_pos r) (j := 0) (p := time r h k q)
    (by simp; omega) fun l e => (ha l e).imp
      (fun h => h.small hk r) (fun h => h.small hk r)

end LogRank.SwapBasis
