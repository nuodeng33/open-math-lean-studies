module

public import LogRank.SpreadTransfer
public import LogRank.SpreadEquivalence

/-! A deterministic communication bound from the arithmetic mean of column counts of binary derivatives. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : I → Y → Y} {ρ : Law I} {μ : Law Y}

omit [Fintype G] [Fintype I] in
theorem option_rep [AddCommGroup G] (T : I → Y → Y) (w : Y → G) (i : I)
    (z : options T w i) : ∃ y, difference T w i y = z.val := by
  obtain ⟨y,_,h⟩ := mem_image.mp z.property
  exact ⟨y,h⟩

omit [Fintype I] [Fintype X] [Fintype Y] in
theorem diff_value (T : I → Y → Y) (f : X → Y → Bool) (i : I) (y : Y) (x : X) :
    difference T (word f) i y x = Translates.value (Translates.change (T i) f x y) :=
  (show ∀ a b : Bool, Translates.value a + Translates.value b =
    Translates.value (xor a b) by decide) (f x y) (f x (T i y))

omit [Fintype I] in
theorem option_le (T : I → Y → Y) (f : X → Y → Bool) (i : I) :
    (options T (word f) i).card ≤
      Fintype.card (Set.range (Function.swap (Translates.change (T i) f))) := by
  choose g he using option_rep T (word f) i
  let V := Function.swap (Translates.change (T i) f)
  let F (z : options T (word f) i) := Set.rangeFactorization V (g z)
  have hi : Function.Injective F := by
    intro a b h
    have hw : V (g a) = V (g b) := congrArg Subtype.val h
    apply Subtype.ext
    rw [← he a,← he b]
    funext x
    rw [diff_value,diff_value]
    exact congrArg Translates.value (congrFun hw x)
  simpa only [Fintype.card_coe] using Fintype.card_le_of_injective _ hi

theorem derivative_divided [Nonempty I] [Nonempty Y]
    (ht : Translates.Uniform T) (f : X → Y → Bool) {b : ℕ}
    (hc : (∑ i, Fintype.card (Set.range (Function.swap (Translates.change (T i) f)))) ≤
      Fintype.card I * 2^b) :
    Divided f ((Paths.signed f).rank * (2^b)^515) := by
  apply transfer (uniform_resets ht) f (by positivity)
  rw [equip_E,← div_eq_inv_mul,div_le_iff₀ (by positivity),mul_comm]
  have hl := (sum_le_sum (s := univ) fun i _ => option_le T f i).trans hc
  exact_mod_cast hl

/-- No group structure on the input domain and no bijectivity of individual
maps are required. The rank on the right is that of the original 0/1 table. -/
theorem derivative_protocol [Nonempty I] [Nonempty Y]
    (ht : Translates.Uniform T) (f : X → Y → Bool) {b : ℕ}
    (hc : (∑ i, Fintype.card (Set.range (Function.swap (Translates.change (T i) f)))) ≤
      Fintype.card I * 2^b) :
    detCommComplexity f ≤ height (commMatrix f).rank + 515*b + 4 := by
  apply (derivative_divided ht f hc).protocol
  rw [pow_add,Nat.mul_comm 515,pow_mul]
  exact Nat.mul_le_mul_right _ ((Paths.signed_rank f).trans
    (Nat.succ_le_of_lt (lt_two_height _)))

end LogRank.Spread
