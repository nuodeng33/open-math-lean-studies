module

public import LogRank.TraceCoverEscape
public import LogRank.CascadeMain

/-! Select disjoint copies before the replacement bits, coordinates, length codes and choice of representative for each word. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

open Erasure Abundant

/-- The same set of positions works after any completion and any later
selection among the available copies, independently for each Boolean word. -/
def Reserve (f : X → Y → Bool) (a p : ℕ) : Prop :=
  ∀ (l m : ℕ), 8*l+3 ≤ p → 3 ≤ m → (4+height (2*a))*(8*m) ≤ l →
  ∀ E : Matrix X Y ℝ, 256*a*nnz E ≤ Fintype.card X*Fintype.card Y →
  ∀ {I : Type} [Fintype I] (b : Y → I) (q k : ℕ),
    Fintype.card I ≤ 2^q → q+3 ≤ 5*l → 0 < k → 2^(3*l+3+q)*(k-1) < Fintype.card Y →
    ∃ (P : Fin (8*m) ↪ X) (L : (Box (8*m) × Fin k) ↪ Y) (i : I),
      (∀ x, b (L x) = i) ∧
      (∀ j x, E (P j) (L x) = 0 ∧ f (P j) (L x) = x.1 j) ∧
      ∀ g : X → Y → Bool, (∀ x y, E x y = 0 → f x y = g x y) →
      ∀ (s : Box (8*m) → Fin k) (u : ℕ), 0 < u →
      ∀ {Z : Type} [Fintype Z] (z : Y → Z → ℝ) (e : Box (8*m)),
        let v := fun x => L (x,s x)
        let Q := fun x j => Cheap u (Function.swap g) z (v x) (P j)
        ((8*m:ℕ):ℝ)/62 < misses Q e ∨ Expensive ((5*u:ℕ):ℝ) (z ∘ v) (m-2)

theorem reserve {p : ℕ} (h : Limits f p (2*a)) : Reserve f a p := by
  intro l m hl hm hx E he I _ b q k hi hq _ hk
  rw [show 256*a = 128*(2*a) by ring] at he
  obtain ⟨i,D,W,hD,hw,hE,⟨C⟩⟩ := (h.erasures l E hl he).coloured b (8*m) q k hi hq hx hk
  have hz (x) (hx' : x ∈ D) (y) (hy : y ∈ W) : E x y = 0 := by
    simpa [Erasure.mask,hw y hy] using hE x hx' y hy
  have pack : ∃ (P : Fin (8*m) ↪ X) (L : (Box (8*m) × Fin k) ↪ Y),
      (∀ x, b (L x) = i) ∧ ∀ j x, E (P j) (L x) = 0 ∧ f (P j) (L x) = x.1 j := by
    rw [← hD]
    exact ⟨C.rows,C.labels,fun x => hw _ (C.inside x),fun j x =>
      ⟨hz _ (C.support j) _ (C.inside x),C.reads j x⟩⟩
  obtain ⟨P,L,hb,hP⟩ := pack
  refine ⟨P,L,i,hb,hP,?_⟩
  intro g hg s u hu Z _ z e
  exact read_cost (f := g) (P := P) (L := fun x => L (x,s x))
    (fun x j => (hg _ _ (hP j (x,s x)).1).symm.trans (hP j (x,s x)).2) hm hu z e

end LogRank.TraceCover
