module

public import LogRank.PeriodQuiet

/-! Either a constant block of fixed relative size, or every column has many balanced partners. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {h c m L : ℕ} {f : X → Y → Bool} {A S T : Finset X} {B V : Finset Y}
variable {y z : Y} {b : Bool}

def Constant (f : X → Y → Bool) (A : Finset X) (B : Finset Y) : Prop :=
  ∃ b, ∀ x ∈ A, ∀ y ∈ B, f x y = b

def Block (f : X → Y → Bool) (A : Finset X) (B : Finset Y) (d : ℕ) :=
  ∃ S ⊆ A, ∃ V ⊆ B, A.card ≤ 2^d * S.card ∧ B.card ≤ 2^d * V.card ∧ Constant f S V

theorem quiet_block (hy : y ∈ B) (hz : V ⊆ B) (hl : B.card ≤ 4*V.card)
    (he : ∀ z ∈ V, 2 * size f A B * (side f A y z b).card ≤ A.card) :
    Block f A B 2 := by
  obtain ⟨T,ht,hk,hc⟩ := quiet hy hz he
  obtain ⟨a,ha⟩ := predominant T (fun x => f x y)
  refine ⟨_,(filter_subset (fun x => f x y = a) T).trans ht,V,hz,?_,hl,⟨a ^^ (!b),?_⟩⟩
  · exact (hk.trans (Nat.mul_le_mul_left _ ha)).trans_eq (mul_assoc 2 2 _).symm
  intro x hx z hz'
  obtain ⟨hx,he'⟩ := mem_filter.mp hx
  have hh := hc x hx z hz'
  rw [he'] at hh
  cases a <;> cases b <;> cases h : f x z <;> simp [h] at hh ⊢

theorem many_partners (hn : ¬ Block f A B 2) (hy : y ∈ B) :
    B.card ≤ 2 * (B.filter (balanced f A (size f A B) y)).card := by
  let R := B.filter (balanced f A (size f A B) y)
  let T (b) := B.filter fun z => 2 * size f A B * (side f A y z b).card < A.card
  have ht (b) : 4*(T b).card < B.card :=
    lt_of_not_ge (fun hu => hn (quiet_block hy (filter_subset _ _) hu
      (fun z hz => (mem_filter.mp hz).2.le)))
  have he : B ⊆ R ∪ (T false ∪ T true) := by
    intro z hz
    by_cases hp : balanced f A (size f A B) y z
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hp⟩)
    apply mem_union_right
    unfold balanced at hp
    push Not at hp
    obtain ⟨b,hb⟩ := hp
    cases b
    · exact mem_union_left _ (mem_filter.mpr ⟨hz,hb⟩)
    exact mem_union_right _ (mem_filter.mpr ⟨hz,hb⟩)
  have hu := (card_le_card he).trans (card_union_le _ _)
  have hh := card_union_le (T false) (T true)
  have := ht false
  have := ht true
  change B.card ≤ 2*R.card
  omega

end LogRank.Periods
