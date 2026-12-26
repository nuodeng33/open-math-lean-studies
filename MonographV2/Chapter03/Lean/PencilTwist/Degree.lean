module
public import PencilTwist.Family
public import Mathlib.RingTheory.AlgebraicIndependent.AlgebraicClosure
public import Mathlib.FieldTheory.IsAlgClosed.AlgebraicClosure

/-! The rational paired map has the same geometric degree as H. -/
@[expose] public section
namespace MultiplicationBudget.PencilTwist
open StagesB MF25.BGenericSquare
noncomputable section
set_option maxHeartbeats 1800000
set_option maxRecDepth 20000
variable {E : Type} [Field E] [CharZero E]

theorem split_preserves (s : Swap) (hs : Function.Involutive s)
    (θ : E) (ht : θ^2 = 2) (x : V E) :
    AlgebraicIndependent ℚ (split s θ x) ↔ AlgebraicIndependent ℚ x := by
  let k := IntermediateField.adjoin ℚ ({θ} : Set E)
  let t : k := ⟨θ,IntermediateField.subset_adjoin ℚ _ (Set.mem_singleton _)⟩
  have ht' : algebraMap k E t = θ := rfl
  have hi : IsIntegral ℚ θ := by
    apply IsIntegral.of_pow (n:=2) (by decide)
    rw [ht]
    simpa only [map_ofNat] using (show IsIntegral ℚ (algebraMap ℚ E (2:ℚ)) from isIntegral_algebraMap)
  let : Algebra.IsAlgebraic ℚ k := IntermediateField.isAlgebraic_adjoin_simple hi
  constructor
  · intro h
    let p : V (MvPolynomial (Fin 31) k) := split s (MvPolynomial.C t) MvPolynomial.X
    have he : (fun i => MvPolynomial.aeval x (p i)) = split s θ x := by
      funext i
      simp only [p,split]
      split_ifs <;> simp [ht']
    have hx := preimage_independent x p (by rw [he];exact h.extendScalars k)
    exact hx.restrictScalars (algebraMap ℚ k).injective
  · intro h
    let p : V (MvPolynomial (Fin 31) k) := fun i =>
      if i < s i then MvPolynomial.C ((2:k)⁻¹) * (MvPolynomial.X i + MvPolynomial.X (s i))
      else if s i < i then MvPolynomial.C ((2*t)⁻¹) * (MvPolynomial.X (s i) - MvPolynomial.X i)
      else MvPolynomial.X i
    let z := split s θ x
    have he : (fun i => MvPolynomial.aeval z (p i)) = x := by
      calc
        _ = unsplit s θ z := by
          funext i
          simp only [p,unsplit]
          split_ifs <;> simp [ht',map_ofNat,div_eq_inv_mul]
        _ = x := (splitEquiv s hs θ (sqrt_ne ht)).left_inv x
    have hz := preimage_independent z p (by rw [he];exact h.extendScalars k)
    exact hz.restrictScalars (algebraMap ℚ k).injective

def splitPoint : V (AlgebraicClosure (L 31)) :=
  algebraMap (L 31) _ ∘ vars 31

theorem splitPoint_independent : AlgebraicIndependent ℚ splitPoint :=
  (labels_independent (MvPolynomial.X : V (P 31)) (MvPolynomial.algebraicIndependent_X _ _)).map'
    (f:=IsScalarTower.toAlgHom ℚ (L 31) (AlgebraicClosure (L 31))) (algebraMap (L 31) _).injective

theorem twist_independent : AlgebraicIndependent ℚ twistFamily := by
  let E := AlgebraicClosure (L 31)
  obtain ⟨θ,hθ⟩ := IsAlgClosed.exists_pow_nat_eq (2:E) zero_lt_two
  let z := split srcSwap θ splitPoint
  have hz : AlgebraicIndependent ℚ z := (split_preserves srcSwap src_twice θ hθ _).mpr
    splitPoint_independent
  have h : AlgebraicIndependent ℚ (H z) := by
    have t := mixed_independent.map' (f:=MvPolynomial.aeval z)
      (algebraicIndependent_iff_injective_aeval.mpr hz)
    have hq := map_H (MvPolynomial.aeval z).toRingHom (MvPolynomial.X : V (P 31))
    have he : (MvPolynomial.aeval z).toRingHom ∘ (MvPolynomial.X : V (P 31)) = z :=
      funext fun i => MvPolynomial.aeval_X _ _
    rw [he] at hq
    rw [←hq]
    exact t
  have hu : AlgebraicIndependent ℚ (twisted splitPoint) := by
    rw [← split_preserves dstSwap dst_twice θ hθ,←split_twisted θ hθ]
    exact h
  rw [←eval_twist] at hu
  exact AlgebraicIndependent.of_comp (MvPolynomial.aeval splitPoint) hu

theorem twisted_degree :
    Module.finrank (K twistFamily) (L 31) =
      Module.finrank (K MF25.BQuarterTwist.actualHFamily) (L 31) := by
  obtain ⟨θ,hθ⟩ := IsAlgClosed.exists_pow_nat_eq (2 : AlgebraicClosure (L 31)) zero_lt_two
  have hy := splitPoint_independent
  have hs := (split_preserves dstSwap dst_twice θ hθ splitPoint).mpr hy
  rw [←geometric_card twistFamily twist_independent splitPoint hy,
    Nat.card_congr (fiber_equivalence θ hθ splitPoint),
    geometric_card mixedFamily mixed_independent _ hs]
  rfl

#print axioms split_preserves
#print axioms twist_independent
#print axioms twisted_degree
end
end MultiplicationBudget.PencilTwist
