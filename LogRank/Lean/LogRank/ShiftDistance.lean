module

public import LogRank.ShiftFixed

/-! Minimum distance and an exact common test at fixed difference degree. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Translates

open Finset Matrix Module LogRankConjecture
open scoped Classical
variable {X Y I : Type} [Fintype X] [Fintype Y] [Fintype I] {k h d : ℕ}


variable {T : I → Y → Y} {f : X → Y → Bool}
variable [Nonempty I]

omit [Fintype X] in
theorem full_distance {a b : X} (he : ∀ z, f a z ≠ f b z) :
    (mismatch (f a) (f b)).card = Fintype.card Y := by
  have heq : mismatch (f a) (f b) = univ := by ext z; simp [he]
  rw [heq,card_univ]

omit [Fintype X] in
/-- The binary polynomial minimum distance argument works for any
pointwise-uniform family of permutations, with no group structure. -/
theorem min_distance (ht : Uniform T) (hb : ∀ i, Function.Bijective (T i))
    (hd : FixedDegree T d f) {a b : X} (hne : f a ≠ f b) :
    Fintype.card Y ≤ 2^d * (mismatch (f a) (f b)).card := by
  induction d generalizing f with
  | zero =>
    rw [FixedDegree] at hd
    have he (z : Y) : f a z ≠ f b z := by
      intro h
      exact hne (funext fun y => (hd a y z).trans (h.trans (hd b z y)))
    rw [full_distance he,pow_zero,one_mul]
  | succ d ih =>
    by_cases he : ∀ z, f a z ≠ f b z
    · rw [full_distance he]
      exact Nat.le_mul_of_pos_left _ (by positivity)
    push Not at he
    obtain ⟨z,hz⟩ := he
    obtain ⟨w,hw⟩ := Function.ne_iff.mp hne
    obtain ⟨i,hi⟩ := reaches ht z w
    have h : change (T i) f a ≠ change (T i) f b := by
      intro eq
      have hv := congrFun eq z
      rw [change,change,hi,hz] at hv
      cases ha : f b z <;> simp [ha] at hv <;> exact hw hv
    rw [FixedDegree] at hd
    apply (ih (hd i) h).trans
    rw [pow_succ,mul_assoc]
    exact Nat.mul_le_mul_left _ (distance_change _ _ _ (hb i))

theorem exact_grid [Nonempty Y] (ht : Uniform T) (hb : ∀ i, Function.Bijective (T i))
    (hd : FixedDegree T d f) (hr : (Paths.signed f).rank ≤ 2 ^ h) :
    ∃ (L : List I) (y : Y), L.length = 2*h+d ∧
      ∀ a b, (∀ z ∈ grid T L y, f a z = f b z) → f a = f b := by
  obtain ⟨L,y,hl,he⟩ := sparse_difference ht hb (2*h+d) f
  refine ⟨L,y,hl,?_⟩
  intro a b hag
  by_contra hn
  apply (he a b hag hn).not_ge
  rw [pow_add,mul_assoc,Nat.mul_comm 2 h,pow_mul]
  exact Nat.mul_le_mul (Nat.pow_le_pow_left hr 2) (min_distance ht hb hd hn)

end LogRank.Translates
