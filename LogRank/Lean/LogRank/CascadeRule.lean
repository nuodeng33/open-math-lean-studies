module

public import LogRank.AbundantMain

/-! Use a different communication allowance at each rank scale. The restriction that witnesses failure selects its own scale. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

open SignTest

def extra : ℕ → ℕ
  | 0 => 0
  | j+1 => SparsePhase.areaCost (j+2)

def spend (p j : ℕ) := p+4+extra j

def Rule (f : X → Y → Bool) (a p : ℕ) :=
  ∀ {I J : Type} [Fintype I] [Fintype J] (l : I ↪ X) (e : J ↪ Y) (j : ℕ),
    let g := fun i j => f (l i) (e j)
    let s := (bitMatrix g).rank
    s ≤ a*4^j+1 → spend p j+1 < s → Direction g ((s+1)/2) (2^spend p j)

theorem Rule.restrict (h : Rule f a p) (l : I ↪ X) (e : J ↪ Y) :
    Rule (fun i j => f (l i) (e j)) a p :=
  fun u v => h (u.trans l) (v.trans e)

theorem Rule.swap (h : Rule f a p) : Rule (Function.swap f) a p := by
  intro I J _ _ l e j
  let g := fun i j => f (e i) (l j)
  change (bitMatrix (Function.swap g)).rank ≤ _ →
    _ < (bitMatrix (Function.swap g)).rank →
    Direction (Function.swap g) (((bitMatrix (Function.swap g)).rank+1)/2) _
  rw [swap_rank]
  exact fun hh he => (h e l j hh he).symm

theorem Rule.strip (hc : Rule f a p) (S : Finset X) : Rule (LogRank.strip f S) a p :=
  hc.restrict (Function.Embedding.subtype _) (Function.Embedding.refl _)

theorem Rule.reduce [Fintype X] (hc : Rule f a p) : Rule (reduced f) a p :=
  hc.restrict ⟨representative f,representative_injective f⟩
    ⟨representative (Function.swap f),representative_injective _⟩

def Level (a p r k c : ℕ) :=
  ∀ {X Y : Type} [Fintype X] [Fintype Y] {f : X → Y → Bool}, Rule f a p →
    (bitMatrix f).rank ≤ r → (bitMatrix f).rank ≤ k+1 → Computes f c

end LogRank.Cascade
