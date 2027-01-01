module

public import LogRank.CanopyEasySide
public import LogRank.AsymBits

/-! Combine the bounded-price rectangle with any rectangle result on two dispersed lists. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.CanopyEasy

open Finset Real Matrix Compression Moment LogRankConjecture
open scoped Classical
variable {H X Y : Type} [Fintype H] [Fintype X] [Fintype Y]
    {f : X → Y → Bool} {U V : Finset X} {T W : Finset Y}
    {x : X → H → ℝ} {y : Y → H → ℝ} {r n u : ℕ} {c L : ℝ}

variable {a b : ℕ} {M G : ℝ}

/-- The subtable alternative includes the original rank, both tail estimates and the loss. -/
def Hard (M G : ℝ) (r : ℕ) : Prop :=
  ∃ (X Y : Type) (_ : Fintype X) (_ : Fintype Y) (_ : Nonempty X) (_ : Nonempty Y)
    (f : X → Y → Bool), (commMatrix f).rank ≤ r ∧ Side M G r f

theorem blocks (h : Budget M L G a b r)
    (hs : ∀ {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
      (f : X → Y → Bool), (commMatrix f).rank ≤ r → Side M G r f →
      ∃ (V : Finset X) (W : Finset Y) (w : Bool),
        Fintype.card X ≤ 2^a * V.card ∧ Fintype.card Y ≤ 2^b * W.card ∧
        ∀ i ∈ V, ∀ j ∈ W, f i j = w) : Asym.Blocks a b r := by
  intro X Y _ _ _ _ f hf
  exact (side_or_rectangle h hf).elim (hs f hf) id

theorem blocks_or_hard (h : Budget M L G a b r) :
    Asym.Blocks a b r ∨ Hard M G r := by
  by_cases hs : Hard M G r
  · exact Or.inr hs
  left
  apply blocks h
  intro X Y _ _ _ _ f hf hside
  exact (hs ⟨X,Y,inferInstance,inferInstance,inferInstance,inferInstance,f,hf,hside⟩).elim

def cost (a b r : ℕ) :=
  height r * (a+height r) + 2 + (height r * (b+height r) + 1)

theorem communicate (h : Asym.Blocks a b r) (hf : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ cost a b r := by
  obtain ⟨P,he,hl,hr,hp⟩ := h.protocol hf
  exact Computes.cost_le ⟨P,he,hp.trans (Nat.add_le_add hl hr)⟩

theorem dichotomy (h : Budget M L G a b r) (hf : (commMatrix f).rank ≤ r) :
    detCommComplexity f ≤ cost a b r ∨ Hard M G r :=
  (blocks_or_hard h).imp_left (fun h' => communicate h' hf)

end LogRank.CanopyEasy
