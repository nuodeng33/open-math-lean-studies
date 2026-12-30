import KSFullPointMissDelete

namespace KSPointMiss
open CategoryTheory KSEraseSources KSProductEnd
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space)
open KSVisibleProduct (subset)
open KSPointPlan (source count)
open KSJointCuts (stalk)
open KSReceipt (Tables)
open KSTag (actual Selection)
open KSFragment (cell)
open KSPointUpper (agrees Arrow)
open scoped KSTag Classical KSOctet KSRealStalk KSSlit KSJointCuts
variable {J : Type} [Fintype J] (probe : J → space) (D : Tables)

def obstruction :=
  ∃ (g : Arrow) (w : Selection),
    admissible g ∧ agrees probe (arrow D) g ∧ g≠arrow D ∧ ¬stableTest g ∧
    KSTag.proper w ∧ respects g w ∧ ((count - Fintype.card J:ℕ):ℚ)/16 ≤ KSTag.sum w

theorem hiddenDifference (t : (missed probe).Nonempty) : obstruction probe D := by
  have v := fails probe D t
  have r : alternative probe D≠arrow D := fun e => v (e.symm ▸ strictArrow D)
  exact ⟨alternative probe D,witness probe,legal probe D,hidden probe D,
    r,v,proper probe t,cut probe D,margin probe⟩

theorem deficit (t : Fintype.card J<count) : obstruction probe D :=
  hiddenDifference probe D (Finset.card_pos.mp
    (lt_of_lt_of_le (Nat.sub_pos_of_lt t) (unseen probe)))

theorem covers (h : KSPointUpper.certificate probe (arrow D))
    (u : Sources) : ∃ j, probe j ∈ subset source u := by
  by_contra! e
  have w : (missed probe).Nonempty := ⟨u,(membership probe u).mpr e⟩
  exact fails probe D w (h _ (legal probe D) (hidden probe D))

theorem bound (h : KSPointUpper.certificate probe (arrow D)) : count ≤ Fintype.card J := by
  by_contra! e
  obtain ⟨g,_,t,w,_,a,_⟩ := deficit probe D e
  exact a (h g t w)

end
end KSPointMiss