module

public import LogRank.AbundantShort
public import LogRank.AbundantWindow

/-! To prevent a frequent cube it suffices to mark a single infrequent word on each candidate support. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable {U D : Finset X} {V : Finset Y}

def pool (f : X → Y → Bool) (V : Finset Y) (U D : Finset X) :=
  V.filter fun y => tag f U y = D

variable [Fintype Y]

def Thick (f : X → Y → Bool) (V : Finset Y) (N : ℕ) (U : Finset X) :=
  ∀ D ⊆ U, Fintype.card Y ≤ N*(pool f V U D).card

theorem rare (f : X → Y → Bool) (V : Finset Y) (U : Finset X) (d N : ℕ)
    (h : ∀ D ⊆ U, D.card = d → ¬ Thick f V N D) :
    ∃ P : Finset X → Finset X,
      ∀ D ∈ small U d, D.card = d → P D ⊆ D ∧ N*(pool f V D (P D)).card < Fintype.card Y := by
  have hh (D : Finset X) : ∃ W : Finset X, D ∈ small U d → D.card = d →
      W ⊆ D ∧ N*(pool f V D W).card < Fintype.card Y := by
    by_cases hc : D ∈ small U d ∧ D.card = d
    · have he := h D (mem_powerset.mp (mem_filter.mp hc.1).1) hc.2
      unfold Thick at he
      push Not at he
      obtain ⟨W,hw,hh⟩ := he
      exact ⟨W,fun _ _ => ⟨hw,hh⟩⟩
    exact ⟨∅,fun h₁ h₂ => (hc ⟨h₁,h₂⟩).elim⟩
  exact Classical.axiomOfChoice hh

def marked (f : X → Y → Bool) (V : Finset Y) (U : Finset X) (d : ℕ) (P : Finset X → Finset X) :=
  ((small U d).filter fun D => D.card = d).biUnion fun D => pool f V D (P D)

theorem lost {P : Finset X → Finset X}
    (h : ∀ D ∈ small U d, D.card = d → P D ⊆ D ∧ N*(pool f V D (P D)).card < Fintype.card Y) :
    N*(marked f V U d P).card ≤ (small U d).card*Fintype.card Y := by
  let S := (small U d).filter fun D => D.card = d
  calc
    _ ≤ N*∑ D ∈ S, (pool f V D (P D)).card := Nat.mul_le_mul_left _ card_biUnion_le
    _ = ∑ D ∈ S, N*(pool f V D (P D)).card := mul_sum ..
    _ ≤ ∑ _ ∈ S, Fintype.card Y := sum_le_sum fun D hD =>
      (h D (mem_filter.mp hD).1 (mem_filter.mp hD).2).2.le
    _ ≤ _ := by rw [sum_const,smul_eq_mul];exact Nat.mul_le_mul_right _ (card_filter_le _ _)

end LogRank.Abundant
