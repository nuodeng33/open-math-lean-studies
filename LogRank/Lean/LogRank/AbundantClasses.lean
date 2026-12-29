module

public import LogRank.SpectrumEnvelope
public import LogRank.SparseIteration

/-! A row splits a set of labels if each bit occurs often. Every large class can be split by almost all rows. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable {U : Finset X} {V : Finset Y}

def missed (f : X → Y → Bool) (V : Finset Y) (b : Bool) (x : X) :=
  (V.filter fun y => f x y ≠ b).card

theorem count (f : X → Y → Bool) (U : Finset X) (V : Finset Y) (b : Bool) :
    misses f U V b = ∑ x ∈ U, missed f V b x := by
  apply Nat.cast_injective (R := ℝ)
  rw [miss_total,Nat.cast_sum]
  apply sum_congr rfl
  intro i _
  rw [missed,card_filter,Nat.cast_sum]
  apply sum_congr rfl
  intro j _
  by_cases h : f i j = b <;> simp [h]

variable [Fintype X] [Fintype Y]

def Balanced (f : X → Y → Bool) (N t : ℕ) :=
  ∀ (U : Finset X) (V : Finset Y), Fintype.card X ≤ 8*N*U.card →
    Fintype.card Y ≤ N*V.card → ∀ b, U.card*V.card ≤ t*misses f U V b

def bad (f : X → Y → Bool) (V : Finset Y) (t : ℕ) (b : Bool) :=
  univ.filter fun x => t*missed f V b x < V.card

variable [Nonempty X] [Nonempty Y]

omit [Nonempty Y] in
theorem Balanced.few (h : Balanced f N t) (hv : Fintype.card Y ≤ N*V.card)
    (b : Bool) : 8*N*(bad f V t b).card < Fintype.card X := by
  by_contra! hn
  have hh := h _ _ hn hv b
  let A := bad f V t b
  have ha : A.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left (Fintype.card_pos.trans_le hn))
  have he : ∑ x ∈ A, t*missed f V b x < ∑ _ ∈ A, V.card :=
    sum_lt_sum_of_nonempty ha fun x hx => (mem_filter.mp hx).2
  rw [← mul_sum,← count,sum_const,smul_eq_mul] at he
  exact he.not_ge hh

omit [Fintype X] [Nonempty X] in
theorem large_fibers [DecidableEq Z] (g : Y → Z) (N : ℕ) :
    ((univ.image g).filter fun z => Fintype.card Y ≤
      N*(univ.filter fun y => g y = z).card).card ≤ N := by
  let F := univ.image g
  let mass := fun z => (univ.filter fun y => g y = z).card
  let G := F.filter fun z => Fintype.card Y ≤ N*mass z
  have hh : ∑ z ∈ F, mass z = Fintype.card Y :=
    (card_eq_sum_card_fiberwise (s := univ) (f := g) (fun _ h => mem_image_of_mem _ h)).symm.trans card_univ
  have ha : (∑ _ ∈ G, Fintype.card Y) ≤ ∑ z ∈ F, N*mass z :=
    (sum_le_sum (s := G) (g := fun z => N*mass z) (fun _ hz => (mem_filter.mp hz).2)).trans
      (sum_le_sum_of_subset_of_nonneg (filter_subset _ _) (fun _ _ _ => Nat.zero_le _))
  rw [sum_const,smul_eq_mul,← mul_sum,hh] at ha
  exact Nat.le_of_mul_le_mul_right ha Fintype.card_pos

end LogRank.Abundant
