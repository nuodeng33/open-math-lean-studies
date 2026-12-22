module

public import StructureCompetition.PencilSelection.PairObstruction

/-!
# A finite certificate for the quotient through drop eleven

PAIR-OBSTRUCTION.md §§3 and 5. The finite tables can be verified
from polynomial identities and the exact triangular recurrence.
The remaining coefficients of the formal Laurent quotient play
no role in the guard computation.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

def initialTable (x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : ℝ) (n : ℕ) : ℝ :=
  if n = 0 then 1 else if n = 1 then 0 else if n = 2 then x₂ else
  if n = 3 then x₃ else if n = 4 then x₄ else if n = 5 then x₅ else
  if n = 6 then x₆ else if n = 7 then x₇ else if n = 8 then x₈ else
  if n = 9 then x₉ else if n = 10 then x₁₀ else if n = 11 then x₁₁ else 0

theorem initialTable_apply (x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ : ℝ) (n : ℕ) :
    initialTable x₂ x₃ x₄ x₅ x₆ x₇ x₈ x₉ x₁₀ x₁₁ n =
    if n = 0 then 1 else if n = 1 then 0 else if n = 2 then x₂ else
    if n = 3 then x₃ else if n = 4 then x₄ else if n = 5 then x₅ else
    if n = 6 then x₆ else if n = 7 then x₇ else if n = 8 then x₈ else
    if n = 9 then x₉ else if n = 10 then x₁₀ else if n = 11 then x₁₁ else 0 := rfl

def InitialRows (p : ℝ[X]) (d : ℕ) (f : ℕ → ℝ) : Prop :=
  ∀ n, n ≤ 11 → p.coeff (d-n) = f n

def QuotientRows (f g r : ℕ → ℝ) : Prop :=
  ∀ n, n ≤ 11 → r n = f n - ∑ i ∈ Finset.range n, r i * g (n-i)

variable {F G : ℝ[X]} {f g r : ℕ → ℝ}

theorem StandardPair.initial (hs : StandardPair F G)
    (hf : InitialRows F 24 f) (hg : InitialRows G 20 g) (hr : QuotientRows f g r)
    (n : ℕ) (hn : n ≤ 11) : ratioAt F G n = r n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
    rw [hs.recur n,hr n hn,revAt_le (by omega : n ≤ 24),hf n hn]
    congr 1
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [ih i (Finset.mem_range.mp hi) (by have := Finset.mem_range.mp hi; omega),
      revAt_le (by omega : n-i ≤ 20),hg (n-i) (by omega)]

theorem initial_read (hg : InitialRows G 20 g) :
    readOdd G = ⟨g 2,g 3,g 4,g 5,g 6,g 7,g 9⟩ := by
  rw [readOdd]
  congr 1
  · exact hg 2 (by decide)
  · exact hg 3 (by decide)
  · exact hg 4 (by decide)
  · exact hg 5 (by decide)
  · exact hg 6 (by decide)
  · exact hg 7 (by decide)
  · exact hg 9 (by decide)

theorem initial_minor (hs : StandardPair F G)
    (hf : InitialRows F 24 f) (hg : InitialRows G 20 g) (hr : QuotientRows f g r) :
    mixedMinor F G =
      let a := alphaQ r
      let b := betaQ r
      let w := OddRows.mk (g 2) (g 3) (g 4) (g 5) (g 6) (g 7) (g 9)
      let z := w.divide a b
      pairedMinor r (g 2-f 2/2) (g 3-f 3/2) z.residue (z.slope a b) := by
  have he := hs.initial hf hg hr
  dsimp only [mixedMinor,pairedMinor,alphaQ,betaQ]
  rw [initial_read hg,show G.coeff 18 = g 2 from hg 2 (by decide),
    show G.coeff 17 = g 3 from hg 3 (by decide),show F.coeff 22 = f 2 from hf 2 (by decide),
    show F.coeff 21 = f 3 from hf 3 (by decide),he 2 (by decide),he 3 (by decide),
    he 6 (by decide),he 7 (by decide),he 8 (by decide),he 9 (by decide),
    he 10 (by decide),he 11 (by decide)]

end
end StructureCompetition.PencilSelection
