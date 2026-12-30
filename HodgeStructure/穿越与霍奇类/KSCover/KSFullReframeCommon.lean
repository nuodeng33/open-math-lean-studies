import KSFullReframeWitnesses

namespace KSReframe
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSSeed KSLocal
open KSDeck (Key Slot V Γ PairFibre FourFibre)

variable (L : LatticeMap)

def initialMatch (z : V) (p : Bool) :=
  agreement (KSDeck.ambient L (KSDeck.slots 4) p).data z
    (KSCov.full (correction L) (slot 4 z) p)
    ((canonical L).source (display 4 z) p false) ((canonical L).source (display 4 z) p true)

def finalMatch (z : V) (p : Bool) :=
  agreement (KSDeck.pairing L (KSDeck.slots 5) p).data z
    (KSCov.target (correction L) (slot 5 z) p)
    ((canonical L).target (display 5 z) p false) ((canonical L).target (display 5 z) p true)

def mixedMatch (z : V) (i j : Bool) :=
  let k := Reflection.which i j
  agreement (KSDeck.between L (KSDeck.slots k) i j).data z
    (KSCov.middle (correction L) (slot k z) i j)
    ((canonical L).via (display k z) false i j) ((canonical L).via (display k z) true i j)

theorem initialMatched (z : V) (h : KSDeck.plane z) (p : Bool) : initialMatch L z p :=
  matchAt _ ((KSDeck.routes L).2.1 p) z h _ _ _
     (first L p false h) (first L p true h)
     (KSDeck.sourceEq L p z h) ((KSDeck.reversing L z).unitSource _ p 0)

theorem finalMatched (z : V) (h : KSDeck.plane z) (p : Bool) : finalMatch L z p :=
  matchAt _ ((KSDeck.routes L).2.2 p) z h _ _ _
     (final L p false h) (final L p true h)
     (KSDeck.targetEq L p z h) (finalLive L p z)

theorem mixedMatched (z : V) (h : KSDeck.plane z) (i j : Bool) : mixedMatch L z i j :=
  matchAt _ ((KSDeck.routes L).1 i j) z h _ _ _
     (mixed L false i j h) (mixed L true i j h)
     (KSDeck.viaEq L i j z h) (mixedLive L i j z h)

def atCentre (k : Fin 6) (z : V) :=
  (∀ i j, k=Reflection.which i j → mixedMatch L z i j) ∧
  (k=4 → ∀ p, initialMatch L z p) ∧
  (k=5 → ∀ p, finalMatch L z p)

theorem allMatched (k : Fin 6) (z : V) (h : KSDeck.plane z) : atCentre L k z :=
  ⟨fun i j _ => mixedMatched _ _ h i j,fun _ => initialMatched _ _ h,
    fun _ => finalMatched _ _ h⟩

end
end KSReframe