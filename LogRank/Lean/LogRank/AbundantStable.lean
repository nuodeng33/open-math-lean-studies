module

public import LogRank.AbundantColour

/-! Many genuine copies of each word and an exact half-unit obstruction for any completion of the altered entries. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Abundant

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure LogRank.Positive
variable {s j a z N l : ℕ} {f : X → Y → Bool} {E : Matrix X Y ℝ}

variable [Fintype X] [Fintype Y]

structure Survives (f : X → Y → Bool) (E : Matrix X Y ℝ) (l t : ℕ) : Prop where
  clean : ∃ (U : Finset X) (V : Finset Y),
    U.card ≤ 8*t*l ∧ Fintype.card Y ≤ 2^(l+1)*V.card ∧
    (∀ i ∈ U, ∀ y ∈ V, E i y = 0) ∧
    ∀ (W : Finset Y) (_ : W ⊆ V) (q d : ℕ), Fintype.card Y ≤ 2^q*W.card →
      q+2*l+2 ≤ 8*l → (4+height t)*d ≤ l →
      ∃ D ⊆ U, D.card = d ∧ Thick f W (2^(q+2*l+2)) D
  coloured : ∀ {I : Type} [Fintype I] (a : Y → I) (d z k : ℕ),
    Fintype.card I ≤ 2^z → z+3 ≤ 5*l → (4+height t)*d ≤ l →
    2^(3*l+3+z)*(k-1) < Fintype.card Y →
    ∃ (i : I) (D : Finset X) (W : Finset Y),
      D.card = d ∧ (∀ y ∈ W, a y = i) ∧ (∀ x ∈ D, ∀ y ∈ W, Erasure.mask E a i x y = 0) ∧
      Nonempty (Copies f D W k)
  completed : ∀ (g : X → Y → Bool), (∀ x y, E x y = 0 → f x y = g x y) →
    ∀ d j z : ℕ, 0 < d → 0 < j → j ≤ 2^z → z+3 ≤ 5*l →
      (4+height t)*(d+1) ≤ l → Maximal (Function.swap g) d j

theorem Balanced.survives [Nonempty X] [Nonempty Y] (h : Balanced f (2^(8*l)) t)
    (ht : 0 < t) (he : 128*t*nnz E ≤ Fintype.card X*Fintype.card Y) :
    Survives f E l t := by
  refine ⟨h.frequent ht he,?_,?_⟩
  · intro I _ a d z k hi hz hd hk
    obtain ⟨i,D,W,hD,hw,hc,hT⟩ := h.colour ht he hz hd hi a
    exact ⟨i,D,W,hD,hw,hc,hT.copies hk⟩
  intro g hv d j z hd hj hi hz hs
  exact maximal_of_forbidden (h.no_menu ht he hz hs) hv hd hj hi

end LogRank.Abundant
