module

public import LogRank.ErasureDirect
public import LogRank.ErasureMix

/-! Public randomness may choose the whole rank-d matrix again on each draw. Zeros in a real score matrix predict false. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Erasure

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Greedy
variable {z a s j : ℕ} {f : X → Y → Bool}

open Real
variable [Fintype X] [Fintype Y] {E : Matrix X Y ℝ} {α : ℝ}

def Guess (M : Matrix X Y ℝ) (x : X) (y : Y) := decide (0 < M x y)

omit [Fintype X] [Fintype Y] in
theorem read_guess (M : Matrix X Y ℝ) : Reads M (Guess M) := by
  intro x y
  simp [Guess]

def RandomSign (f : X → Y → Bool) (E : Matrix X Y ℝ) (d : ℕ) (α : ℝ) :=
  ∃ (I : Type) (_ : Fintype I) (p : I → ℝ) (M : I → Matrix X Y ℝ),
    (∀ i, 0 ≤ p i) ∧ (∑ i, p i) = 1 ∧ (∀ i, (M i).rank ≤ d) ∧
    ∀ x y, E x y = 0 → α ≤ ∑ i, p i * hit (f x y) (Guess (M i) x y)

omit [Fintype X] in
theorem RandomSign.mix (h : RandomSign f E d α) : Mix f E d α := by
  obtain ⟨I,_,p,M,hp,hu,hr,he⟩ := h
  exact ⟨I,‹_›,p,fun i => Guess (M i),hp,hu,
    fun i => Reads.small (read_guess _) (hr i),he⟩

theorem Mix.protocol (h : Mix f 0 d (2/3)) :
    detCommComplexity f ≤ height (commMatrix f).rank*(128*d)+1 :=
  Small.direct (Respond.small (Mix.respond h)) le_rfl

theorem RandomSign.protocol (h : RandomSign f 0 d (2/3)) :
    detCommComplexity f ≤ height (commMatrix f).rank*(128*d)+1 :=
  h.mix.protocol

theorem RandomSign.variable_bound {x : ℝ} (h : RandomSign f 0 d (1/2+x))
    (hx : 0 < x) (hx' : x ≤ 1/2) :
    detCommComplexity f ≤ height (commMatrix f).rank*⌊d*log (6/x^2)/(x^2/6)⌋₊+1 := by
  apply Small.direct _ le_rfl
  intro n C
  exact Nat.le_floor ((le_div_iff₀ (by positivity)).mpr
    (Respond.bias (Mix.respond h.mix) hx hx' C))

omit [Fintype X] in
theorem Cube.refutes (C : Cube f E n) (hn : 128*d < n) (M : Matrix X Y ℝ) (hr : M.rank ≤ d) :
    (∑ w, ∑ i, hit (f (C.points i) (C.labels w)) (Guess M (C.points i) (C.labels w))) <
      (2:ℝ)^n*n*(2/3) := by
  simp only [C.reads]
  exact two_thirds (Reads.small (read_guess _) hr) C.points C.labels hn

end LogRank.Erasure
