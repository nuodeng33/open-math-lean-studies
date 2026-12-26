import ReflectionB.GenericParity

/-! Chapter 4 §4.7. Convert the generic degree symbol into statements
about the actual ordered fibers, counting complex and real inverse labels. -/
namespace MultiplicationBudget.DropUnion
open OrderedB ReflectionB MvPolynomial
noncomputable section

def OddComplexDegree : Prop :=
  ∃ p : MP 33, p ≠ 0 ∧ ∀ y : Slots ℂ, aeval y p ≠ 0 →
    Finite (Fiber y) ∧ Odd (Nat.card (Fiber y))

theorem odd_complex_degree_iff : OddComplexDegree ↔ Odd OrderedB.N := by
  constructor
  · rintro ⟨p,hp,h⟩
    obtain ⟨x,hx⟩ := (independent_dense (n:=33)).nonempty
    have hi : AlgebraicIndependent ℚ (up x) := complex_independent hx
    have hne : aeval (up x) p ≠ 0 := fun he => hp (algebraicIndependent_iff.mp hi p he)
    exact (geometric hi).2 ▸ (h _ hne).2
  intro hN
  obtain ⟨p,hp,h⟩ := generic_degree
  refine ⟨p,hp,?_⟩
  intro y hy
  exact ⟨(h y hy).1,by rw [(h y hy).2];exact hN⟩

def CommonOddCounts : Prop :=
  ∃ p : MP 33, p ≠ 0 ∧ IsOpen {x : Slots ℝ | aeval x p ≠ 0} ∧
    Dense {x : Slots ℝ | aeval x p ≠ 0} ∧
    (∀ y : Slots ℂ, aeval y p ≠ 0 →
      Finite (Fiber y) ∧ Nat.card (Fiber y) = OrderedB.N ∧ Odd (Nat.card (Fiber y))) ∧
    (∀ x : Slots ℝ, aeval x p ≠ 0 →
      Finite (Fiber x) ∧ Odd (Nat.card (Fiber x)))

theorem common_odd_counts_iff : CommonOddCounts ↔ Odd OrderedB.N := by
  constructor
  · rintro ⟨p,hp,_,_,h,_⟩
    exact odd_complex_degree_iff.mp ⟨p,hp,fun y hy => ⟨(h y hy).1,(h y hy).2.2⟩⟩
  intro hN
  obtain ⟨p,hp,h⟩ := generic_degree
  refine ⟨p,hp,(rational_dense hp).1,(rational_dense hp).2,?_,?_⟩
  · intro y hy
    obtain ⟨hf,he⟩ := h y hy
    exact ⟨hf,he,by rw [he]; exact hN⟩
  intro x hx
  have he : aeval (up x) p ≠ 0 := by
    rw [up,←Ultra.natural_eval]
    exact fun e => hx (Complex.ofReal_injective (e.trans (map_zero Complex.ofRealHom).symm))
  obtain ⟨_,hf,_,hpar⟩ := (h _ he).elim from_geometric
  exact ⟨hf,Nat.not_even_iff_odd.mp (fun hEven =>
    (Nat.not_even_iff_odd.mpr hN) (Nat.even_iff.mpr
      (hpar.symm.trans (Nat.even_iff.mp hEven))))⟩

#print axioms OddComplexDegree
#print axioms odd_complex_degree_iff
#print axioms CommonOddCounts
#print axioms common_odd_counts_iff
end
end MultiplicationBudget.DropUnion
