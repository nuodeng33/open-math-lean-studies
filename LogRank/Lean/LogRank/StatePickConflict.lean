module

public import LogRank.StatePickCount

/-! In a sufficiently balanced table one feature map cannot distinguish all the marked groups from their opposite answers. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.StatePick

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Angle Real BinaryGrowth
variable {t c e : ℝ} [Fintype X] [Fintype Y] [Fintype Z]

open Abundant
variable {a p j : ℕ} {f : X → Y → Bool} {z : Matrix X Z ℝ} {S T U : Finset X}

variable {P : X → Finset Y}

def Tests (f : X → Y → Bool) (z : Matrix X Z ℝ) (P : X → Finset Y) (t : ℝ) :=
  ∀ (y : Y) (w : Bool) (S U : Finset X), S.Nonempty → U.Nonempty →
    (∀ x ∈ S, y ∈ P x ∧ f x y = w) → (∀ x ∈ U, f x y ≠ w) → Trial z t S U

variable [Nonempty Y]

omit [Fintype X] in
theorem conflict (ht : T.Nonempty) (hz : Stable z t T n)
    (hh : Tests f z P t) (hp : ∀ x ∈ T, Fintype.card Y ≤ 2^q*(P x).card)
    (hb : ∀ w, 8*2^q*(bad (Function.swap f) T a w).card ≤ Fintype.card Y)
    (hq : q+2 ≤ n) (ha : a ≤ 2^n) : False := by
  let B := bad (Function.swap f) T a
  have hs : 2*2^q*(B false ∪ B true).card ≤ Fintype.card Y := by
    refine (Nat.mul_le_mul_left _ (card_union_le _ _)).trans ?_
    have h₀ : 8*2^q*(B false).card ≤ Fintype.card Y := hb false
    have h₁ : 8*2^q*(B true).card ≤ Fintype.card Y := hb true
    rw [mul_assoc] at h₀ h₁
    rw [mul_assoc,mul_add]
    omega
  obtain ⟨y,hy,he⟩ := many ht _ hs hp
  obtain ⟨w,S,hS,h₀,hw⟩ := bit he f
  have hn : y ∉ B w := by
    cases w
    · exact fun h => hy (mem_union_left _ h)
    · exact fun h => hy (mem_union_right _ h)
  have hi : T.card ≤ a*missed (Function.swap f) T w y := by
    by_contra! hv
    exact hn (mem_filter.mpr ⟨mem_univ _,hv⟩)
  have hp' := ht.card_pos
  let U := T.filter (fun x => f x y ≠ w)
  have hu : T.card ≤ 2^n*U.card := hi.trans (Nat.mul_le_mul_right _ ha)
  have hl : S.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp'.trans_le h₀))
  have hm : U.Nonempty := Finset.card_pos.mp (Nat.pos_of_mul_pos_left (hp'.trans_le hu))
  exact hz S hS U (filter_subset _ _) (h₀.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right
    (by decide) hq))) hu (hh y w S U hl hm hw (fun _ h => (mem_filter.mp h).2))

end LogRank.StatePick
