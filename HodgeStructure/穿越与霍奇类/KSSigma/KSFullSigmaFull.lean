import KSFullSigmaIntersection

namespace KSDegree
open Complex KSTorus KSSeed
open scoped Matrix Manifold ContDiff
noncomputable section

theorem rankTwoTests (j : Bool) :
    Isogeny P P Z ∧ Nat.card (induce Z).ker = 32 ∧
    SimpleBundle (before j).bundle ∧ SimpleBundle (mid j).finalBundle ∧
    ContMDiffVectorBundle ω Column (before j).bundle.Fiber 𝓘(ℂ,P.Space) ∧
    ContMDiffVectorBundle ω Column (mid j).finalBundle.Fiber 𝓘(ℂ,P.Space) ∧
    hermitian (detLine (before j)) = KSSeed.D j ∧ hermitian (upper j) = K j ∧
    pf (detLine (before j)) = -1 ∧ pf (upper j) = -8 ∧ pf (lower j) = -8 ∧
    mixed (lower j) (upper j) = 16 ∧
    (∀ a x (v : Column), (mid j).twist a x *ᵥ ![v 0,0] = ![(lower j).F a x*v 0,0] ∧
      ((mid j).twist a x *ᵥ v) 1 = (upper j).F a x*v 1) ∧
    (∀ a b, (lower j).D a b + (upper j).D a b = 0) ∧
    ∀ (H : AddSubgroup Period) [Finite (Period ⧸ H)] (h : CharacterOn H)
        (w : Pair → Column),
      let d := normalized h (someScale H)
      (carries (before j).pull h w → 2*d X XI+d Y YI < 1/2) ∧
      (carries (mid j).twist h w → d X XI+d Y YI < 0) := by
  have a := rankTwo j
  have b := seeds j
  have c := top j
  exact ⟨a.1,a.2.1,a.2.2.2.1,a.2.2.2.2.1,b.1,b.2.2.2.2.2.1,(pure j).1,(pure j).2,
    c.1,c.2.1,c.2.2.1,c.2.2.2,blocks j,fun r s => by rw [zeroSum,neg_add_cancel],
    fun H _ h w => strict j H h w⟩

end
end KSDegree