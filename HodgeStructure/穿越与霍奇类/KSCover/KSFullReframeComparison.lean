import KSFullReframeReduction

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal KSKoszul
open KSDeck (Key Slot V Γ PairFibre FourFibre)

variable (b : Bool) (k : Fin 6) (x : KSPatch.D) (z : V)

def paths (S : Reflection KSHol.Keys (Fin 2) ℂ) (v : KSLocal.Chart KSHol.Keys)
    (L : LatticeMap) :=
  (∀ i j, k=Reflection.which i j →
    agreement (KSDeck.between L (KSDeck.slots k) i j).data z
      (KSCov.middle (correction L) (slot k z) i j)
      (S.via v false i j) (S.via v true i j)) ∧
  (k=4 → ∀ p, agreement (KSDeck.ambient L (KSDeck.slots 4) p).data z
    (KSCov.full (correction L) (slot 4 z) p)
    (S.source v p false) (S.source v p true)) ∧
  (k=5 → ∀ p, agreement (KSDeck.pairing L (KSDeck.slots 5) p).data z
    (KSCov.target (correction L) (slot 5 z) p)
    (S.target v p false) (S.target v p true))

theorem compared (h : KSDeck.plane z) (t : KSDeck.planeMap k z = KSPatch.onBase b x) :
    paths k z (localInput b) (KSPatch.physical b k x) (KSSeed.before b) := by
  have r := allMatched (KSSeed.before b) k z h
  have a : KSPatch.tuple (KSPatch.onBase b x) = display k z :=
    congrArg KSPatch.tuple t.symm
  rw [paths,restricted]
  constructor
  · rintro i j e
    rw [via,via,physical,a]
    subst k
    exact r.1 i j rfl
  constructor
  · rintro rfl p
    rw [launch,launch,physical,a]
    exact r.2.1 rfl p
  rintro rfl p
  rw [arrive,arrive,physical,a]
  exact r.2.2 rfl p

def joined :=
  KSPatch.holds b x k ∧
  (∀ v, ((KSPatch.source b KSCov.standard).θ v).map atOrigin =
    KSHol.flip (KSSeed.before b) (v.val 0)) ∧
  (∃ z, KSDeck.plane z ∧ KSDeck.planeMap k z = KSPatch.onBase b x) ∧
  ∀ z, KSDeck.plane z → KSDeck.planeMap k z = KSPatch.onBase b x →
    paths k z (localInput b) (KSPatch.physical b k x) (KSSeed.before b)

theorem anywhere (u : x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k) :
    joined b k x := by
  have e : KSPatch.onBase b x ∈ KSDeck.surface k := (KSPatch.crossing _ _ _).mpr u
  rw [←KSDeck.cover] at e
  exact ⟨KSPatch.everywhere _ _ _ u,comparison _,e,compared _ _ _⟩

end
end KSReframe