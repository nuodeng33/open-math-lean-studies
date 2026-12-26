import FirstFour019
import BReflection.OddResidue31
import Mathlib.RingTheory.Nullstellensatz

/-! The full unit test can use a single algebraically closed field.
Only that test may discard the discriminant condition. Over an odd
residue extension the square test is retained, while the last corner
is impossible by the norm obstruction for 3. -/
namespace MultiplicationBudget.BReflection.TransferWide
noncomputable section
set_option maxHeartbeats 2400000
set_option maxRecDepth 22000

namespace Reduction

theorem geometric_unit (K : Type) [Field K] [IsAlgClosed K]
    (p n fuel : ℕ) [Fact (Nat.Prime p)] [Algebra (ZMod p) K] (inputRows : List ℕ) :
    (1 : MvPolynomial (Fin n) (ZMod p)) ∈ Ideal.span (generators p n fuel inputRows) ↔
      ¬∃ z : ℕ → K, ∀ t ∈ inputRows, evalSPoly n z (unpackSPoly fuel t) = 0 := by
  constructor
  · rintro h ⟨z,hz⟩
    exact unit_exclusion z hz h
  intro h
  by_contra bad
  have hn : Ideal.span (generators p n fuel inputRows) ≠ ⊤ := by
    intro he
    exact bad (by rw [he]; exact Submodule.mem_top)
  obtain ⟨J,hmax,hsub⟩ := Ideal.exists_le_maximal _ hn
  obtain ⟨w,hw⟩ := MvPolynomial.eq_vanishingIdeal_singleton_of_isMaximal K hmax
  rw [hw] at hsub
  let z : ℕ → K := fun i => if hi : i < n then w ⟨i,hi⟩ else 0
  have eq : (fun i : Fin n => z i.val) = w := by
    funext i
    simp [z,i.isLt]
  apply h
  refine ⟨z,?_⟩
  intro t ht
  rw [←aeval_spolyToMvPoly (p:=p) n z,eq]
  exact (MvPolynomial.mem_vanishingIdeal_singleton_iff w _).mp
    (hsub (Ideal.subset_span ⟨t,ht,rfl⟩))

end Reduction
namespace System019.Cut

variable {K : Type} [Field K]

def determinantTest (a : Fin 5 → K) : Prop :=
  let z := fromFive a
  let d := D z
  let k := slope z
  let P := qLine z (z 9) k 2
  let b := linearQ P d
  let c := P 0
  z 1 ≠ 0 ∧ d ≠ 0 ∧ minors d b c (remainders z (z 9) k d b c)

def regularPieces (test : (Fin 5 → K) → Prop) : Prop :=
  (∃ w : Fin 4 → K, w 2 ≠ 0 ∧ test (openF w)) ∨
  (∃ w : Fin 3 → K, coeffH (w 0) (w 1) ≠ 0 ∧ test (openH w))

def exceptionalPiece (test : (Fin 5 → K) → Prop) : Prop :=
  ∃ w : Fin 3 → K, w 0^2 = 3 ∧ test (cornerH w)

theorem four_separate :
    FourOrFewer K ↔ regularPieces (K:=K) reducedTest ∨ exceptionalPiece (K:=K) reducedTest := by
  unfold FourOrFewer regularPieces exceptionalPiece
  rw [or_assoc]

section
variable [CharP K 31] [IsAlgClosed K]

theorem determinants_complete (a : Fin 5 → K) : reducedTest a ↔ determinantTest a := by
  let z := fromFive a
  let d := D z
  let k := slope z
  let P := qLine z (z 9) k 2
  let b := linearQ P d
  let c := P 0
  let v := remainders z (z 9) k d b c
  change (z 1 ≠ 0 ∧ d ≠ 0 ∧ Test d b c v) ↔ (z 1 ≠ 0 ∧ d ≠ 0 ∧ minors d b c v)
  refine and_congr_right fun _ => and_congr_right fun hd => ?_
  rw [minors_iff _ _ _ hd]
  exact ⟨And.left,fun hm => ⟨hm,fun _ => IsAlgClosed.exists_pow_nat_eq _ (by decide)⟩⟩

theorem geometric_pieces :
    (∃ z : ℕ → K, equations z ∧ z 1 ≠ 0 ∧ D z ≠ 0) ↔
      regularPieces (K:=K) determinantTest ∨ exceptionalPiece (K:=K) determinantTest := by
  rw [open_equivalence,test_four,four_separate]
  have h : (reducedTest (K:=K)) = determinantTest :=
    funext (fun a => propext (determinants_complete a))
  rw [h]

theorem geometric_criterion (F : Type) [Field F] [IsAlgClosed F]
    [CharP F 31] [Algebra (ZMod 31) F] :
    (1 : Poly) ∈ ideal ↔
      (∀ z : ℕ → F, equations z → z 1 ≠ 0 ∧ D z ≠ 0) ∧
      ¬regularPieces (K:=F) determinantTest ∧ ¬exceptionalPiece (K:=F) determinantTest := by
  have hu : (1 : Poly) ∈ ideal ↔ ¬∃ z : ℕ → F, equations z :=
    Reduction.geometric_unit F 31 10 2502 orig
  rw [hu,← not_or,← geometric_pieces]
  constructor
  · intro h
    refine ⟨fun z hz => (h ⟨z,hz⟩).elim,?_⟩
    rintro ⟨z,hz,_⟩
    exact h ⟨z,hz⟩
  · rintro ⟨hs,h⟩ ⟨z,hz⟩
    exact h ⟨z,hz,hs z hz⟩

end

section
variable [Algebra (ZMod 31) K] [FiniteDimensional (ZMod 31) K]

theorem corner_impossible (ho : Odd (Module.finrank (ZMod 31) K))
    (test : (Fin 5 → K) → Prop) : ¬exceptionalPiece test := by
  rintro ⟨w,hw,_⟩
  have ns : ¬IsSquare (3 : K) := by
    simpa only [map_ofNat] using
      nonsquare_odd_extension (ZMod 31) K ho mod31_three_nonsquare
  exact ns ⟨w 0,by rw [← pow_two,hw]⟩

theorem odd_open_iff [CharP K 31] (ho : Odd (Module.finrank (ZMod 31) K)) :
    (∃ z : ℕ → K, equations z ∧ z 1 ≠ 0 ∧ D z ≠ 0) ↔
      regularPieces (K:=K) reducedTest := by
  rw [open_equivalence,test_four,four_separate,or_iff_left (corner_impossible ho _)]

end

#print axioms Reduction.geometric_unit
#print axioms determinants_complete
#print axioms geometric_pieces
#print axioms geometric_criterion
#print axioms corner_impossible
#print axioms odd_open_iff
end System019.Cut
end
end MultiplicationBudget.BReflection.TransferWide
