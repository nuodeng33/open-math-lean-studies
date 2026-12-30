import KSFullLocusEdges

namespace KSLocus
open Filter Topology KSLocale KSRegular KSPin
open scoped Matrix Manifold ContDiff
noncomputable section

open KSNetwork (directRegular oppositeRegular)
variable (L : KSSeed.LatticeMap)

theorem direct : location (directRegular L) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.first L
  exact ⟨basePoint (directRegular L) a,fun i => atWest (directRegular L) i (b i),
    fun j => atCenter (directRegular L) j (c j),fun j => atEast (directRegular L) j (d j),oppositePoint (directRegular L) e⟩

theorem opposite : location (oppositeRegular L) := by
  obtain ⟨a,b,c,d,e⟩ := KSReduced.second L
  exact ⟨basePoint (oppositeRegular L) a,fun i => atWest (oppositeRegular L) i (b i),
    fun j => atCenter (oppositeRegular L) j (c j),fun j => atEast (oppositeRegular L) j (d j),oppositePoint (oppositeRegular L) e⟩

theorem all :
    (∀ l : KSSeed.LatticeMap, location (directRegular l) ∧ location (oppositeRegular l)) ∧
    (∀ l : KSSeed.LatticeMap,
      KSVanishing.five (directRegular l) ∧ KSVanishing.five (oppositeRegular l)) ∧
    (∃ D : KSReceipt.Tables, KSOutcome.actual D) ∧
    (∀ D : KSReceipt.Tables, KSOutcome.actual D) :=
  ⟨fun l => ⟨direct l,opposite l⟩,KSVanishing.all⟩

end
end KSLocus