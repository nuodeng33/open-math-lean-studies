import KSFullThetaChartHom

namespace KSSeed
open KSTorus Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

theorem analyticEntry {A : Pair → R2} {p : Pair}
    (h : ContDiffAt ℂ ω (fun z => op (A z)) p) (i j : Fin 2) :
    DifferentiableAt ℂ (fun z => A z i j) p := by
  have k := (h.clm_apply (contDiffAt_const (c:=Pi.single j (1:ℂ)))).differentiableAt (by simp)
  have t := differentiableAt_pi.mp k i
  simpa only [opEval,Matrix.mulVec_single_one,Matrix.col_apply] using t

theorem liftEntire {T : Period → Pair → R2} {B : Core} {g : Surface → R2}
    (p : Presents T B) (h : Action T) (e : holomorphic B g) (i j : Fin 2) :
    Differentiable ℂ (fun z => universal T g z i j) := by
  intro w
  apply analyticEntry _ i j
  have a : ContDiffAt ℂ ω (fun z => op (framed T g (quotient w) (quotient z))) w :=
    ((p.framedAnalytic g e (quotient w)).comp w (analyticQuotient w)).contDiffAt
  have b : ContDiffAt ℂ ω (fun z => op (T (-offset w) (z+displacement (offset w)))) w :=
    ((h.analytic _).comp (contDiff_id.add contDiff_const)).contDiffAt
  have c := (b.clm_comp a).clm_comp (h.analytic (offset w)).contDiffAt
  apply c.congr_of_eventuallyEq
  filter_upwards [h.localFormula g w] with z hz
  rw [hz,opMult,opMult]

def rigid (T : Period → Pair → R2) : Prop :=
  ∀ g : Pair → R2, (∀ i j, Differentiable ℂ (fun z => g z i j)) →
    (∀ a z, g (z+displacement a) * T a z = T a z * g z) →
    ∃ c : ℂ, ∀ z, g z = c • (1:R2)

theorem globalSimple {T : Period → Pair → R2} {B : Core}
    (p : Presents T B) (h : Action T) (r : rigid T)
    (g : Surface → R2) (e : holomorphic B g) :
    ∃ c : ℂ, ∀ x, g x = c • (1:R2) := by
  obtain ⟨c,hc⟩ := r (universal T g) (liftEntire p h e) (h.natural g)
  refine ⟨c,fun x => ?_⟩
  exact (h.atCanonical g x).symm.trans (hc _)

abbrev EndFibre (B : Core) (x : Surface) := B.Fiber x →L[ℂ] B.Fiber x

def analyticEnd (B : Core) (f : ∀ x, EndFibre B x) : Prop :=
  ContMDiff 𝓘(ℂ,P.Space) (𝓘(ℂ,P.Space).prod 𝓘(ℂ,FibreMap)) ω
    (fun x => TotalSpace.mk' FibreMap x (f x) : Surface → TotalSpace FibreMap (EndFibre B))

theorem opSurj (f : FibreMap) : ∃ A, op A = f := by
  refine ⟨f.toLinearMap.toMatrix',?_⟩
  apply ContinuousLinearMap.ext
  intro v
  change (f.toLinearMap.toMatrix'.mulVecLin) v = _
  rw [LinearMap.mulVecLin_toMatrix']
  rfl

theorem scalarSections {T : Period → Pair → R2} {B : Core}
    (p : Presents T B) (h : Action T) (r : rigid T)
    (f : ∀ x, EndFibre B x) (e : analyticEnd B f) :
    ∃ c : ℂ, ∀ x, ∀ v : B.Fiber x, f x v = c • v := by
  choose g hg using fun x => opSurj (f x)
  have a : holomorphic B g := by
    have m : matrixSection B g =
      (fun x => TotalSpace.mk' FibreMap x (f x) : Surface → TotalSpace FibreMap (EndFibre B)) := by
      funext x
      rw [matrixSection,hg]
    rw [holomorphic,m]
    exact e
  obtain ⟨c,hc⟩ := globalSimple p h r g a
  refine ⟨c,fun x v => ?_⟩
  have a' (F : FibreMap) (e' : op (g x) = F) (w : Column) : F w = c • w := by
    rw [←e',hc x,opEval,Matrix.smul_mulVec,Matrix.one_mulVec]
  exact a' _ (hg x) v

end
end KSSeed