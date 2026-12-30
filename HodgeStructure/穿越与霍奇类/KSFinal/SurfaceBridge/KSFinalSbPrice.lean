import KSFinalSfPrice
import TurnBook

namespace KSFinal
noncomputable section
namespace SurfaceBridge
open Surface CellCost Dyadic.Fermat Dyadic.Fermat.Letter

open scoped Classical

variable {A : Type} [AddCommMonoid A] {C : A→ℕ→Prop} {N : ℕ} {X : Fin (N+1)→A}

/-- All additive real lower certificates valid on every buildable target.
    The topology is pointwise convergence. -/
abbrev Quotes (C : A→ℕ→Prop) :=
  {p : A→ℝ // (∀ x y, p (x+y)=p x+p y) ∧ ∀ x n, C x n → p x≤n}

def zeroQuote (C : A→ℕ→Prop) : Quotes C :=
  ⟨fun _ => 0,fun _ _ => (zero_add _).symm,fun _ _ _ => Nat.cast_nonneg _⟩

theorem inhabited (C : A→ℕ→Prop) : Nonempty (Quotes C) := ⟨zeroQuote C⟩

def quote (p : Quotes C) : A →+ ℝ where
  toFun := p.val
  map_zero' := by
    have h := p.property.1 0 0
    rw [zero_add] at h
    linarith
  map_add' := p.property.1

theorem allowed (p : Quotes C) {x : A} {n : ℕ} (h : C x n) : quote p x≤n :=
  p.property.2 x n h

theorem point (x : A) : Continuous (fun p : Quotes C => quote p x) :=
  (continuous_apply x).comp continuous_subtypeVal

def rest (X : Fin (N+1)→A) (i : Fin (N+1)) :=
  ∑ j∈Finset.univ.erase i, X j

theorem restore (X : Fin (N+1)→A) (i : Fin (N+1)) :
    rest X i+X i=∑ j,X j := Finset.sum_erase_add _ _ (Finset.mem_univ _)

structure Data (C : A→ℕ→Prop) (X : Fin (N+1)→A) : Prop where
  atom : ∀ i, C (X i) 1
  save : C (∑ i,X i) N
  localBuild : ∀ i, C (rest X i) N
  localQuote : ∀ j, ∃ p : Quotes C, ∀ i, quote p (X i)=if i=j then 0 else 1

/-- Only the original build predicate and a global lower certificate
    occur in the request. No known optimum is built into this definition. -/
def OK (C : A→ℕ→Prop) (X : Fin (N+1)→A) (ε : ℝ) (p : Quotes C) (i : Fin (N+1)) :=
  ∃ n, C (rest X i) n ∧ (n:ℝ)≤quote p (rest X i)+ε

end SurfaceBridge
end
end KSFinal
