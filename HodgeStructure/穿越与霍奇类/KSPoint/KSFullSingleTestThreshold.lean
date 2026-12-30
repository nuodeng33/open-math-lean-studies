import KSFullPointMissAdversary

namespace KSSingleTest
open CategoryTheory KSProductEnd KSPointUpper KSPointMiss
open scoped Matrix Manifold ContDiff
noncomputable section

open KSReceipt (Tables)
open KSPointPlan (sites count source)
open KSGrid (Labels)
open KSOctet (space)
open KSVisibleProduct (subset)
open scoped KSTag KSOctet KSRealStalk KSSlit
variable (D : Tables) {J : Type} [Fintype J]

theorem extend (t : count ≤ Fintype.card J) :
    ∃ probe : J → space, unconditional probe (arrow D) := by
  have h : Fintype.card Labels ≤ Fintype.card J := KSPointPlan.size.le.trans t
  obtain ⟨i⟩ := Function.Embedding.nonempty_of_card_le h
  let p := Function.invFun i
  have e : Function.LeftInverse p i := Function.leftInverse_invFun i.injective
  refine ⟨sites ∘ p,?_⟩
  intro g x
  apply upper D g
  intro r
  have u := x (i r)
  change (KSJointCuts.stalk (sites r)).map (arrow D)=(KSJointCuts.stalk (sites r)).map g
  rw [←show sites (p (i r))=sites r from congrArg sites (e r)]
  exact u

theorem threshold :
    (∃ probe : J → space, certificate probe (arrow D)) ↔ count ≤ Fintype.card J := by
  constructor
  · rintro ⟨probe,h⟩
    exact bound probe D h
  intro h
  obtain ⟨probe,t⟩ := extend D h
  exact ⟨probe,certificateOf probe _ t⟩

theorem stronger :
    (∃ probe : J → space, unconditional probe (arrow D)) ↔ count ≤ Fintype.card J := by
  refine ⟨?_,extend D⟩
  rintro ⟨probe,h⟩
  exact bound probe D (certificateOf probe _ h)

end
end KSSingleTest