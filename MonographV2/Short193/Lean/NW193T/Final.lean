module
public import NW193T.Prepare
public import S193.Four
@[expose] public section
namespace MultiplicationBudget.BReflection.TransferWide.System193
open MultiplicationBudget.BReflection.TransferWide.Packet
set_option maxHeartbeats 0
set_option maxRecDepth 180000

theorem coefficients_preserved : Review193.orig = orig := rfl

theorem sys193_reflection_tenth_complete_affine_ideal_b : (MvPolynomial.X (⟨10, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ Review193.orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  rw [coefficients_preserved]
  exact project_b completeRows
#print axioms sys193_reflection_tenth_complete_affine_ideal_b

theorem sys193_reflection_tenth_complete_affine_ideal_w : (MvPolynomial.X (⟨9, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ Review193.orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  rw [coefficients_preserved]
  exact project_w completeRows
#print axioms sys193_reflection_tenth_complete_affine_ideal_w

theorem sys193_reflection_tenth_complete_affine_ideal_g : (MvPolynomial.X (⟨8, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ Review193.orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  rw [coefficients_preserved]
  exact project_g completeRows
#print axioms sys193_reflection_tenth_complete_affine_ideal_g

theorem sys193_reflection_tenth_complete_affine_ideal_r : (MvPolynomial.X (⟨7, by decide⟩ : Fin 11) : MvPolynomial (Fin 11) (ZMod 31)) ∈ Ideal.span {g | ∃ raw ∈ Review193.orig, g = spolyToMvPoly 31 11 (unpackSPoly 2502 raw)} := by
  rw [coefficients_preserved]
  exact project_r completeRows
#print axioms sys193_reflection_tenth_complete_affine_ideal_r

theorem direct_original :
    (MvPolynomial.X (10 : Fin 11) ∈ firstIdeal) ∧ (MvPolynomial.X (9 : Fin 11) ∈ firstIdeal) ∧
    (MvPolynomial.X (8 : Fin 11) ∈ firstIdeal) ∧ (MvPolynomial.X (7 : Fin 11) ∈ firstIdeal) :=
  four_original completeRows
#print axioms direct_original

theorem obstruction193 {K : Type} [CommRing K] [Algebra (ZMod 31) K] (x : ℕ → K)
    (hrows : ∀ u ∈ Review193.orig.take 11, evalSPoly 11 x (unpackSPoly 2502 u)=0) :
    x 10=0 ∧ x 9=0 ∧ x 8=0 ∧ x 7=0 :=
  original_vanishing completeRows x hrows
#print axioms obstruction193
end MultiplicationBudget.BReflection.TransferWide.System193
