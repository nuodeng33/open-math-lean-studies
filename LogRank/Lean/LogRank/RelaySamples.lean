module

public import LogRank.RelayExact

/-! Integer vertex weights can be simulated by ordinary repeated labels. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {f : X → Y → Bool} {R : Finset X} {S : Finset Y}

def Typical (f : X → Y → Bool) (c : ℕ) :=
  ∀ (U V : Type) [Fintype U] [Fintype V] [Nonempty U] [Nonempty V]
    (l : U → X) (r : V → Y), ∃ (A : Finset U) (B : Finset V),
    15*Fintype.card U ≤ 16*A.card ∧ 15*Fintype.card V ≤ 16*B.card ∧
    Computes (fun (i : A) (j : B) => f (l i) (r j)) c

abbrev samples (w : X → ℕ) := Σ x, Fin (w x)

variable [Fintype X]

def original {w : X → ℕ} (x : samples w) : X := x.1

theorem card_samples (w : X → ℕ) : Fintype.card (samples w) = mass w := by
  simp [samples,Fintype.card_sigma,mass]

theorem debt_samples (w : X → ℕ) (S : Finset X) :
    (univ.filter (fun i : samples w => original i ∉ S)).card = mass (debt w S) := by
  rw [card_filter]
  unfold samples original
  rw [Fintype.sum_sigma]
  unfold mass
  apply sum_congr rfl
  intro x _
  by_cases hx : x ∈ S <;> simp [hx,debt]

theorem fit_image {w : X → ℕ} {A : Finset (samples w)}
    (ha : 15*Fintype.card (samples w) ≤ 16*A.card) :
    Fits 16 w (A.image original) := by
  have hs : A ⊆ univ.filter (fun i => original i ∈ A.image original) :=
    fun i hi => mem_filter.mpr ⟨mem_univ _,mem_image_of_mem _ hi⟩
  have hm := card_le_card hs
  have ht := card_filter_add_card_filter_not (s := univ)
    (fun i : samples w => original i ∈ A.image original)
  rw [card_univ,debt_samples,card_samples] at ht
  rw [card_samples] at ha
  unfold Fits
  omega

end LogRank.Relay
