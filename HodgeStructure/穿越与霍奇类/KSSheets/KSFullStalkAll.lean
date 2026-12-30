import KSFullStalkFamilies

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSGerm (V)
open KSDeck (Γ)
open KSSeed (Period)
open KSSummand (Small)

def certified (B : KSReceipt.Tables) :=
  KSDg.tested B ∧ (∀ j, KSPush.actual (B j)) ∧
  (∀ j, allFamilies (B j)) ∧ forward (B false) ∧ reverse (B true)

theorem all :
    (∃ B : KSReceipt.Tables, certified B) ∧ (∀ B : KSReceipt.Tables, certified B) ∧
    (∀ k p b, KSReframe.simple k b (KSDeck.planeMap k p) ↔
      ∃ x : Box (Small Period (R Period)), D (singlePair p b) x=0 ∧
        ¬∃ y, D (singlePair p b) y=x) ∧
    (∀ k p, KSDeck.planeMap k p ∈ KSDeck.surface k ↔
      ∃ x : Both (Small Γ (R Γ)), product (f p) (g p) x=0 ∧
        ¬∃ y, product (f p) (g p) y=x) := by
  obtain ⟨B,k,h⟩ := KSPush.all.1
  exact ⟨⟨B,k,h,fun _ => complete _,forwards _,reversed _⟩,
    fun Y => ⟨(KSPush.all.2 Y).1,(KSPush.all.2 Y).2,fun _ => complete _,forwards _,reversed _⟩,
    fun k p b => KSActive.nonzeroSingle p b k,fun k p => KSActive.nonzeroPair p k⟩

end
end KSStalk