import KSFullPlaneBridge

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V I)
open KSReframe (slot correction localInput)

variable (b : Bool) (k : Fin 6) (x : KSPatch.D) (z : V)

def paths (S : Reflection KSHol.Keys (Fin 2) ℂ) (v : KSLocal.Chart KSHol.Keys)
    (L : LatticeMap) :=
  (∀ i j, k=Reflection.which i j →
    Lift.agreement (between L (admissible k) i j) z
      (KSCov.middle (correction L) (slot k z) i j)
      (S.via v false i j) (S.via v true i j)) ∧
  (k=4 → ∀ p, Lift.agreement (ambient L (admissible 4) p) z
    (KSCov.full (correction L) (slot 4 z) p)
    (S.source v p false) (S.source v p true)) ∧
  (k=5 → ∀ p, Lift.agreement (pairing L (admissible 5) p) z
    (KSCov.target (correction L) (slot 5 z) p)
    (S.target v p false) (S.target v p true))


theorem compared (h : KSDeck.plane z) (t : KSDeck.planeMap k z = KSPatch.onBase b x) :
    paths k z (localInput b) (KSPatch.physical b k x) (KSSeed.before b) := by
  have a := KSReframe.compared b k x z h t
  exact ⟨fun i j e => Lift.upgrade _ (a.1 i j e),
    fun u p => Lift.upgrade _ (a.2.1 u p),
    fun u p => Lift.upgrade _ (a.2.2 u p)⟩

def joined :=
  KSReframe.joined b k x ∧
  ∀ z, KSDeck.plane z → KSDeck.planeMap k z = KSPatch.onBase b x →
    paths k z (localInput b) (KSPatch.physical b k x) (KSSeed.before b)

theorem anywhere (u : x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k) :
    joined b k x := ⟨KSReframe.anywhere _ _ _ u,compared _ _ _⟩

end
end KSPlane