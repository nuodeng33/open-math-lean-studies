import KSFullPatchAnalytic

namespace KSPatch
open KSSeed KSOuter Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open scoped KSOuter.Atlas

def centre (x : D) := Atlas.chart x x

def coordinates (b : Bool) (k : Fin 6) (x y : D) :=
  code b k (Atlas.chart x y-centre x)

def sectionAt (b : Bool) (k : Fin 6) (x : D) (z : V) :=
  Atlas.project (centre x+reverse b k z)

theorem centreProj (x : D) : Atlas.project (centre x) = x := Atlas.returns (Atlas.central x)

theorem localCentre (b : Bool) (k : Fin 6) (x : D) : coordinates b k x x = 0 := by
  rw [coordinates,centre,sub_self,codeZero]

theorem sectionCentre (b : Bool) (k : Fin 6) (x : D) : sectionAt b k x 0 = x := by
  rw [sectionAt,backZero,add_zero,centreProj]

theorem localAnalytic (b : Bool) (k : Fin 6) (x : D) :
    ContMDiffAt 𝓘(ℂ,W) 𝓘(ℂ,V) ω (coordinates b k x) x :=
  (codeAnalytic b k).contMDiff.contMDiffAt.comp x
    ((Atlas.chartAnalytic x (Atlas.central x)).sub contMDiffAt_const)

theorem sectionAnalytic (b : Bool) (k : Fin 6) (x : D) :
    ContMDiff 𝓘(ℂ,V) 𝓘(ℂ,W) ω (sectionAt b k x) :=
  Atlas.projectAnalytic.comp (contDiff_const.add (reverseAnalytic b k)).contMDiff

theorem onDomain (b : Bool) (k : Fin 6) (x y : D)
    (p : y ∈ (Atlas.chart x).source) :
    sectionAt b k x (coordinates b k x y) = y := by
  rw [sectionAt,coordinates,backCode,add_sub_cancel,Atlas.returns p]

theorem roundDomain (b : Bool) (k : Fin 6) (x : D) :
    ∀ᶠ y in 𝓝 x, sectionAt b k x (coordinates b k x y) = y := by
  filter_upwards [(Atlas.chart x).open_source.mem_nhds (Atlas.central x)] with y p
  exact onDomain b k x _ p

theorem roundChart (b : Bool) (k : Fin 6) (x : D) :
    ∀ᶠ z in 𝓝 0, coordinates b k x (sectionAt b k x z) = z := by
  have e : Atlas.project (centre x) ∈ (Atlas.chart x).source := by
    rw [centreProj]
    exact Atlas.central _
  have k₀ : Tendsto (fun z => centre x+reverse b k z) (𝓝 0) (𝓝 (centre x)) := by
    have u : Continuous (fun z => centre x+reverse b k z) :=
      (continuous_const (y:=centre x)).add (reverseAnalytic b k).continuous
    simpa only [backZero,add_zero] using (u.continuousAt (x:=0)).tendsto
  filter_upwards [k₀.eventually (Atlas.affine e)] with z q
  rw [coordinates,sectionAt,q,centreProj,add_sub_cancel_left]
  change code b k (centre x+reverse b k z-centre x) = z
  rw [add_sub_cancel_left,codeBack]

end
end KSPatch