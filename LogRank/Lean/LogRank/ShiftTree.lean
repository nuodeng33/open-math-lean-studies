module

public import LogRank.ShiftChoice

/-! Iterate the common-list lemma through an adaptive tree of binary changes. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


open Paths
variable {T : I → Y → Y} {f : X → Y → Bool}

theorem price [Nonempty I] [Nonempty Y] (ht : Uniform T)
    (hr : (signed f).rank ≤ 2 ^ h) (hp : ∀ i, profiles (change (T i) f) ≤ 2 ^ k) :
    profiles f ≤ 2 ^ (1 + (2*h+1)*k) := by
  have h₂ : (signed f).rank ^ 2 < 2 ^ (2*h+1) := by
    rw [pow_succ 2 (2*h),Nat.mul_comm 2 h,pow_mul]
    have hh := Nat.pow_le_pow_left hr 2
    have : 0 < (2^h)^2 := by positivity
    omega
  obtain ⟨y⟩ := ‹Nonempty Y›
  obtain ⟨s,hs⟩ := pick ht f h₂ y
  apply (encode T f y s hs).trans
  rw [pow_add,pow_one,mul_comm (2*h+1) k,pow_mul]
  apply Nat.mul_le_mul_left
  exact (prod_le_prod (s := univ) fun j _ => hp (s j)).trans_eq
    (by rw [prod_const,card_univ,Fintype.card_fin])

/-- The family of changes may be reselected at each node. -/
inductive Order : ℕ → (X → Y → Bool) → Prop
  | zero {g : X → Y → Bool} (h : ∀ x y z, g x y = g x z) : Order 0 g
  | step {g : X → Y → Bool} {n : ℕ} {S : Type} [Fintype S] [Nonempty S]
      (t : S → Y → Y) (h : Uniform t) (children : ∀ i, Order n (change (t i) g)) :
      Order (n+1) g

def cost : ℕ → ℕ → ℕ
  | 0, _ => 1
  | n+1, h => 1 + (2*h+1) * cost n (2*h)

theorem order_rows [Nonempty Y] (hf : Order d f) (hr : (signed f).rank ≤ 2^h) :
    profiles f ≤ 2 ^ cost d h := by
  induction hf generalizing h with
  | @zero g hg =>
    obtain ⟨y⟩ := ‹Nonempty Y›
    have hi : Function.Injective (fun r : Set.range g => r.val y) := by
      rintro ⟨_,a,rfl⟩ ⟨_,b,rfl⟩ he
      change g a y = g b y at he
      exact Subtype.ext (funext fun z => (hg a z y).trans (he.trans (hg b y z)))
    simpa [profiles,cost] using Fintype.card_le_of_injective _ hi
  | step t ht _ ih =>
    rw [cost]
    apply price ht hr
    intro i
    apply ih i
    rw [Nat.mul_comm 2 h,pow_mul]
    exact (change_rank _ _).trans (Nat.pow_le_pow_left hr 2)

end LogRank.Translates
