import KSFullTurnRoutes

namespace KSTurn
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (Γ V slots)
open KSLocal (Reflection)
open KSSeed (LatticeMap)
open KSPlane (grid nerve displays)
variable {L : LatticeMap} (s : KSSingle.Twelve L)

theorem starts (p : Bool) :
    (nerve (dual (dual (KSDeck.ambient L (slots 4) p))).data).cech.EqualNonzero
      (first s p false) (first s p true) := by
  apply equalClasses (start s p false) (start s p true)
  · intro z h
    exact congrArg _ (KSDeck.sourceEq L p z h)
  intro q
  apply KSArrow.firstPresent L p false
  exact (evaluation (KSDeck.ambient L (slots 4) p)).faithful
     (q.trans (map_zero _).symm)

theorem via (i j : Bool) :
    let k := Reflection.which i j
    (nerve ((dual (KSDeck.outgoing L (slots k) j)).hom
       (dual (KSDeck.incoming L (slots k) i))).data).cech.EqualNonzero
        (middle s false i j) (middle s true i j) := by
  intro k
  apply equalClasses (between s false i j) (between s true i j)
  · intro z h
    exact congrArg _ (KSDeck.viaEq L i j z h)
  intro q
  apply KSArrow.leftPresent L i j false
  exact (transpose (KSDeck.incoming L (slots k) i) (KSDeck.outgoing L (slots k) j)).faithful
     (q.trans (map_zero _).symm)

theorem ends (p : Bool) :
    (nerve (dual (KSDeck.ambient L (slots 5) p)).data).cech.EqualNonzero
      (final s p false) (final s p true) :=
  equalClasses (finish s p false) (finish s p true)
    (KSDeck.targetEq L p) (KSDeck.targetNZ L p)

def reverseOK :=
  (∀ i j, let k := Reflection.which i j
    (nerve ((dual (KSDeck.outgoing L (slots k) j)).hom
       (dual (KSDeck.incoming L (slots k) i))).data).cech.EqualNonzero
        (middle s false i j) (middle s true i j)) ∧
  (∀ p, (nerve (dual (dual (KSDeck.ambient L (slots 4) p))).data).cech.EqualNonzero
      (first s p false) (first s p true)) ∧
  (∀ p, (nerve (dual (KSDeck.ambient L (slots 5) p)).data).cech.EqualNonzero
      (final s p false) (final s p true))

theorem all : reverseOK s := ⟨via s,starts s,ends s⟩

theorem actual :
    ∃ B : KSReceipt.Tables, (∀ j, KSCob.survives (B j)) ∧
      (B false).cancels ∧ reverseOK (B true) ∧ KSReceipt.proofFor B := by
  obtain ⟨B,h⟩ := KSReceipt.complete.2.2.1
  exact ⟨B,fun j => KSCob.nonzero (B j),(B false).every.2.2,all _,h⟩

end
end KSTurn