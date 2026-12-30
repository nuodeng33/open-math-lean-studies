import KSFullReceiptPoints

namespace KSReceipt
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Γ V)
open KSReframe (slot correction localInput)

variable (b : Bool) (k : Fin 6) (x : KSPatch.D) (z : V)

def paths (S : Reflection KSHol.Keys (Fin 2) ℂ) (v : KSLocal.Chart KSHol.Keys)
    (L : LatticeMap) (s : KSSingle.Twelve L) :=
  (∀ i j, k=Reflection.which i j →
    evaluate (KSPlane.between L (KSPlane.admissible k) i j) z
      (KSCov.middle (correction L) (slot k z) i j)
      (S.via v false i j) (S.via v true i j)
      (KSArrow.middle L i j false (s.middle i j false))
      (KSArrow.middle L i j true (s.middle i j true))) ∧
  (k=4 → ∀ p, evaluate (KSPlane.ambient L (KSPlane.admissible 4) p) z
    (KSCov.full (correction L) (slot 4 z) p)
    (S.source v p false) (S.source v p true)
    (KSArrow.initial L p false (s.opening p false))
    (KSArrow.initial L p true (s.opening p true))) ∧
  (k=5 → ∀ p, evaluate (KSPlane.pairing L (KSPlane.admissible 5) p) z
    (KSCov.target (correction L) (slot 5 z) p)
    (S.target v p false) (S.target v p true)
    (KSArrow.final L p false (s.closing p false))
    (KSArrow.final L p true (s.closing p true)))


theorem compared (s : KSSingle.Twelve (before b)) (h : KSDeck.plane z)
    (t : KSDeck.planeMap k z = KSPatch.onBase b x) :
    paths k z (localInput b) (KSPatch.physical b k x) (before b) s := by
  have a : KSPatch.tuple (KSPatch.onBase b x) = KSReframe.display k z :=
    congrArg KSPatch.tuple t.symm
  rw [paths,KSReframe.restricted]
  constructor
  · rintro i j e
    rw [KSReframe.via,KSReframe.via,KSReframe.physical,a]
    subst k
    exact passing s z h i j
  constructor
  · rintro rfl p
    rw [KSReframe.launch,KSReframe.launch,KSReframe.physical,a]
    exact entering s z h p
  rintro rfl p
  rw [KSReframe.arrive,KSReframe.arrive,KSReframe.physical,a]
  exact leaving s z h p

def joined (s : KSSingle.Twelve (before b)) :=
  KSPlane.joined b k x ∧
  ∀ z, KSDeck.plane z → KSDeck.planeMap k z = KSPatch.onBase b x →
    paths k z (localInput b) (KSPatch.physical b k x) (before b) s

theorem anywhere (s : KSSingle.Twelve (before b))
    (u : x ∈ KSPatch.firstSheet b k ∩ KSPatch.secondSheet b k) :
    joined b k x s := ⟨KSPlane.anywhere _ _ _ u,fun z => compared b k x z s⟩

end
end KSReceipt