module

public import LogRank.AbundantClasses

/-! All heavy classes can be split by one and the same row, even when it must lie in a prescribed half of the rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y] [DecidableEq Z]

def fiber (g : Y → Z) (z : Z) := univ.filter fun y => g y = z

def Splits (f : X → Y → Bool) (N t : ℕ) (g : Y → Z) (x : X) :=
  ∀ y : Y, Fintype.card Y ≤ N*(fiber g (g y)).card →
    ∀ b, (fiber g (g y)).card ≤ t*missed f (fiber g (g y)) b x

theorem Balanced.split (h : Balanced f N t) (hN : 0 < N)
    (g : Y → Z) (A : Finset X) (ha : Fintype.card X ≤ 2*A.card) :
    ∃ x ∈ A, Splits f N t g x := by
  let G := (univ.image g).filter fun z => Fintype.card Y ≤ N*(fiber g z).card
  have hg : G.card ≤ N := large_fibers g N
  let F := fun z => bad f (fiber g z) t false ∪ bad f (fiber g z) t true
  have hh (z) (hz : z ∈ G) : 8*N*(F z).card ≤ 2*Fintype.card X := by
    have hb := h.few (V := fiber g z) (mem_filter.mp hz).2
    apply (Nat.mul_le_mul_left _ (card_union_le _ _)).trans
    rw [mul_add,two_mul]
    exact Nat.add_le_add (hb false).le (hb true).le
  have he : 8*N*(G.biUnion F).card ≤ 2*N*Fintype.card X := calc
    _ ≤ 8*N*∑ z ∈ G, (F z).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ z ∈ G, 8*N*(F z).card := mul_sum ..
    _ ≤ G.card*(2*Fintype.card X) := by
      simpa only [sum_const,smul_eq_mul] using sum_le_sum hh
    _ ≤ _ := (Nat.mul_le_mul_right _ hg).trans_eq (by ring)
  have hx : ¬ A ⊆ G.biUnion F := by
    intro hs
    have hi := (Nat.mul_le_mul_left _ (card_le_card hs)).trans he
    have hv := Nat.mul_le_mul_left N ha
    have hp := Nat.mul_pos hN (Fintype.card_pos (α := X))
    nlinarith
  obtain ⟨x,ha',hx'⟩ := not_subset.mp hx
  refine ⟨x,ha',fun y hy b => ?_⟩
  by_contra! hn
  apply hx'
  refine mem_biUnion.mpr ⟨g y,mem_filter.mpr ⟨mem_image_of_mem _ (mem_univ _),hy⟩,?_⟩
  have hu : x ∈ bad f (fiber g (g y)) t b := mem_filter.mpr ⟨mem_univ _,hn⟩
  cases b
  · exact mem_union_left _ hu
  exact mem_union_right _ hu

end LogRank.Abundant
