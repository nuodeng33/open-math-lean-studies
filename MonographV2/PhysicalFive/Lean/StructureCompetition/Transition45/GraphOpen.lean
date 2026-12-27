module

public import StructureCompetition.Transition45.Slices

/-! A parameterized analytic local chart is open jointly, including the unchanged parameter directions. -/

@[expose] public section

namespace StructureCompetition.Transition45
open Filter Topology Set
noncomputable section

variable {P : Type*} [NormedAddCommGroup P] [NormedSpace ℝ P] [CompleteSpace P]
    {p : P} {x : Shape} {W S : P × Shape → Shape}
open Metric

theorem graph_regular (ha : AnalyticAt ℝ S (p,x)) (hi : Regular S (p,x)) :
    (fderiv ℝ (fun z => (S z,z.1)) (p,x)).IsInvertible := by
  let φ := ha.hasStrictFDerivAt.implicitFunctionDataOfProdDomain hi
  have hp : φ.pt = (p,x) :=
    ha.hasStrictFDerivAt.pt_implicitFunctionDataOfProdDomain hi
  have hf : φ.leftFun = S :=
    ha.hasStrictFDerivAt.leftFun_implicitFunctionDataOfProdDomain hi
  have hs : φ.rightFun = Prod.fst :=
    ha.hasStrictFDerivAt.rightFun_implicitFunctionDataOfProdDomain hi
  have eq : φ.prodFun = fun z => (S z,z.1) := by
    funext z
    rw [φ.prodFun_apply,hf,hs]
  rw [← eq,← hp]
  exact φ.isInvertible_fderiv_prodFun

def graphMap (S : P × Shape → Shape) (z : P × Shape) := (z.1,S z)

theorem graph_open {A : Set (P × Shape)} (h : IsOpen A)
    (ha : AnalyticOnNhd ℝ S A) (hi : ∀ z ∈ A, Regular S z) :
    IsOpen (graphMap S '' A) := by
  have ho : IsOpen ((fun z => (S z,z.1)) '' A) :=
    image_open h (fun z hz => (ha _ hz).prod analyticAt_fst)
      (fun z hz => graph_regular (ha _ hz) (hi _ hz))
  have he : graphMap S '' A = Prod.swap '' ((fun z => (S z,z.1)) '' A) := by
    rw [image_image]
    rfl
  rw [he]
  exact (Homeomorph.prodComm Shape P).isOpenMap _ ho

end
end StructureCompetition.Transition45
