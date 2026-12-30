import KSFullHeightAxis

namespace KSHeight
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

def mass (b : Bool) (s : Vertex) (c : Vec) :=
  ∑ i : active s, coeff ((vertex b s).chart.rows ((vertex b s).label i)) c ^ 2

def rawMass (s : Vertex) (k : Probe) :=
  ∑ i : active s, (2*((basis s *ᵥ probe k) (KSOuter.take s i)))^2

theorem measured (b : Bool) (s : Vertex) (k : Probe) :
    mass b s (axis b k) = rawMass s k :=
  sum_congr rfl fun i _ => congrArg (fun z : ℤ => z^2)
    (component b s ((vertex b s).label i) k)

theorem costs : rawMass 0 0 = 4 ∧ rawMass 1 0 = 12 := by decide +kernel

theorem separates (b : Bool) (s t : Vertex)
    (p : ∀ k, KSHeight.fixed (vertex b s) (axis b k) ↔
                KSHeight.fixed (vertex b t) (axis b k))
    (e : KSHeight.fixed (vertex b s) (axis b 0) →
         mass b s (axis b 0) = mass b t (axis b 0)) :
    s=t := by
  have q (k : Probe) : table s k = table t k := by
    have h := (possible b s k).symm.trans ((p k).trans (possible b t k))
    exact Bool.eq_iff_iff.mpr h
  rcases choice s t q with h|⟨rfl,rfl⟩|⟨rfl,rfl⟩
  · exact h
  · have r := e ((possible _ _ _).mpr (by decide))
    rw [measured,measured,costs.1,costs.2] at r
    omega
  have r := e ((possible _ _ _).mpr (by decide))
  rw [measured,measured,costs.1,costs.2] at r
  omega

abbrev Eight := Fin 4 ⊕ Fin 4
abbrev Joint (s t : Vertex) := active s ⊕ active t

def left (k : Probe) : Eight → ℤ := Sum.elim (axis false k) 0
def right (k : Probe) : Eight → ℤ := Sum.elim 0 (axis true k)

theorem leftRow (A D : Rows) (i : Fin 4) (f : Vec) (g : Vec) :
    coeff (KSOuter.plus A D (.inl i)) (Sum.elim f g) = coeff (A i) f := by
  simp [coeff,Fintype.sum_sum_type,KSOuter.plus]

theorem rightRow (A D : Rows) (i : Fin 4) (f : Vec) (g : Vec) :
    coeff (KSOuter.plus A D (.inr i)) (Sum.elim f g) = coeff (D i) g := by
  simp [coeff,Fintype.sum_sum_type,KSOuter.plus]

theorem leftValue (s t : Vertex) (i : Fin 4) (f : Vec) (g : Vec) :
    coeff ((pair s t).chart.rows (.inl i)) (Sum.elim f g) =
      coeff ((vertex false s).chart.rows i) f :=
  leftRow (vertex false s).chart.rows (vertex true t).chart.rows i f g

theorem rightValue (s t : Vertex) (i : Fin 4) (f : Vec) (g : Vec) :
    coeff ((pair s t).chart.rows (.inr i)) (Sum.elim f g) =
      coeff ((vertex true t).chart.rows i) g :=
  rightRow (vertex false s).chart.rows (vertex true t).chart.rows i f g

theorem fixedBoth (s t : Vertex) (f g : Vec) :
    fixed (pair s t) (Sum.elim f g) ↔
      fixed (vertex false s) f ∧ fixed (vertex true t) g := by
  constructor
  · intro h
    constructor
    · intro i p
      rw [←leftValue s t i f g]
      exact h _ p
    intro i p
    rw [←rightValue s t i f g]
    exact h _ p
  rintro ⟨a,b⟩ (i|i) p
  · rw [leftValue]
    exact a i p
  rw [rightValue]
  exact b i p

theorem fixedZero (b : Bool) (s : Vertex) : fixed (vertex b s) 0 := by
  intro _ _
  simp [coeff]

theorem leftFixed (s t : Vertex) (k : Probe) :
    fixed (pair s t) (left k) ↔ fixed (vertex false s) (axis false k) := by
  rw [left,fixedBoth,and_iff_left (fixedZero _ _)]

theorem rightFixed (s t : Vertex) (k : Probe) :
    fixed (pair s t) (right k) ↔ fixed (vertex true t) (axis true k) := by
  rw [right,fixedBoth,and_iff_right (fixedZero _ _)]

end
end KSHeight