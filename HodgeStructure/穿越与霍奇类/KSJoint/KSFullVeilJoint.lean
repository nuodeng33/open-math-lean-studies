import KSFullVeilLinear

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

open KSTag

abbrev Whole := Ambient Atlas.Eight
abbrev Net := KSOuter.Lattice Atlas.Eight

theorem readLZ (s t : Vertex) (a : Net) (i : Four) :
    latticeRows (pair s t).chart.rows a (.inl i) =
      latticeRows (vertex false s).chart.rows (lhs a) i := by
  apply displacementInjective
  have h := KSTag.readL s t (embed a) i
  rw [onLattice,show lhs (embed a) = embed (lhs a) from rfl,onLattice] at h
  exact h

theorem readRZ (s t : Vertex) (a : Net) (i : Four) :
    latticeRows (pair s t).chart.rows a (.inr i) =
      latticeRows (vertex true t).chart.rows (rhs a) i := by
  apply displacementInjective
  have h := KSTag.readR s t (embed a) i
  rw [onLattice,show rhs (embed a) = embed (rhs a) from rfl,onLattice] at h
  exact h

theorem fullGrid (s t : Vertex) (a : Net) :
    (pair s t).admissible a ↔
      (vertex false s).admissible (lhs a) ∧ (vertex true t).admissible (rhs a) := by
  constructor
  · intro p
    constructor
    · intro i e
      rw [←readLZ s t]
      exact p _ e
    intro i e
    rw [←readRZ s t]
    exact p _ e
  rintro ⟨u,v⟩ (i|i) e
  · rw [readLZ];exact u i e
  rw [readRZ];exact v i e

def combined (s t : Vertex) (a : Net) (x : Whole) (i : KSHeight.Joint s t) : Input :=
  let r := (pair s t).label i
  (latticeRows (pair s t).chart.rows a r,applyRows (pair s t).chart.rows x r)

theorem leftEntry (s t : Vertex) (a : Net) (x : Whole) (i : active s) :
    combined s t a x (.inl i) = entry false s (lhs a) (lhs x) i := by
  let n := KSOuter.take s i
  exact Prod.ext (readLZ s t a n) (readL s t x n)

theorem rightEntry (s t : Vertex) (a : Net) (x : Whole) (i : active t) :
    combined s t a x (.inr i) = entry true t (rhs a) (rhs x) i := by
  let n := KSOuter.take t i
  exact Prod.ext (readRZ s t a n) (readR s t x n)

def exponent (s t : Vertex) (a : Net) (x : Whole) (i : KSHeight.Joint s t) :=
  turn (handed s t i) (phase (KSHeight.species s t i) (combined s t a x i))

theorem separated (s t : Vertex) (a : Net) (x : Whole) :
    ∑ i, exponent s t a x i =
      stage false s (lhs a) (lhs x) - stage true t (rhs a) (rhs x) := by
  rw [Fintype.sum_sum_type]
  simp only [exponent,handed,KSHeight.species,Sum.elim_inl,Sum.elim_inr,leftEntry,rightEntry,
    turnReverse,sum_neg_distrib,stage,signedSum,sub_eq_add_neg]

end
end KSVeil