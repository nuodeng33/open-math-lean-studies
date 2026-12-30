import KSFullCovCharts

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

open KSSeed KSGerm KSHol Filter Topology

variable (L : LatticeMap)

def adapted (i j x : Surface) :=
  ContinuousLinearMap.inCoordinates Column L.bundle.Fiber Column L.bundle.Fiber
    i (-x) j x (KSHol.iso L x)

def coordinates (i j x : Surface) : R2 :=
  CChange L.pull x j x * KSHol.flip L x * CChange L.pull i (-x) (-x)

theorem actualValue {i j x : Surface}
    (a : -x ∈ (P.chart i).source) (b : x ∈ (P.chart j).source) :
    adapted L i j x = op (coordinates L i j x) := by
  have p : -x ∈ L.bundle.baseSet (L.bundle.indexAt i) := a
  have q : x ∈ L.bundle.baseSet (L.bundle.indexAt j) := b
  rw [adapted,KSHol.iso,coordinates,opMult,opMult]
  apply (L.bundle.inCoordinates_eq L.bundle (op (KSHol.flip L x)) p q).trans
  rfl

theorem pointCoords (v : Keys) :
    ∀ᶠ z in 𝓝 (0:V), (initial L v).fn z =
      coordinates L (-(v.val 0)) (v.val 0) (v.val z) := by
  filter_upwards [present v (standard v),present (-v) (standard (-v)),
    KSHol.realized L v] with z a b h
  have k : adapted L (-(v.val 0)) (v.val 0) (v.val z) =
      op (coordinates L (-(v.val 0)) (v.val 0) (v.val z)) := actualValue L b a
  have e := h.trans k
  apply Matrix.ext
  intro i j
  have r := congrArg (fun T : FibreMap => T (Pi.single j 1) i) e
  simpa only [initial,opEval,Matrix.mulVec_single_one,Matrix.col_apply] using r

theorem changeCoords {i j k l x : Surface}
    (a : -x ∈ (P.chart i).source) (b : x ∈ (P.chart j).source)
    (c : -x ∈ (P.chart k).source) (d : x ∈ (P.chart l).source) :
    CChange L.pull j l x * coordinates L i j x * CChange L.pull k i (-x) =
      coordinates L k l x := by
  rw [coordinates,coordinates,←mul_assoc,←mul_assoc,
      cocycle L (show x ∈ overlap x j from ⟨P.source _,b⟩) d,mul_assoc,
      cocycle L (show -x ∈ overlap k i from ⟨c,a⟩) (P.source _)]

theorem actualGerm (u : Choices) (v : Keys) :
    ∀ᶠ z in 𝓝 (0:V),
      op ((constrained L u v).fn z) =
        adapted L (u (-v)).val (u v).val (v.val z) := by
  filter_upwards [pointCoords L v,present v (standard v),present (-v) (standard (-v)),
    present v (u v),present (-v) (u (-v))] with z e a b c d
  change op (CChange L.pull (v.val 0) (u v).val (v.val z) *
     (initial L v).fn z * CChange L.pull (u (-v)).val (-(v.val 0)) (-(v.val z))) = _
  rw [e,actualValue L d c]
  exact congrArg op (changeCoords L b a d c)

end
end KSCov