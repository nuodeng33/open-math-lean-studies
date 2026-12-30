import KSFullSmoothEquivariant

namespace KSSmooth
open Complex KSSeed
open scoped Matrix ContDiff
noncomputable section

def Compatible (D : Period → Pair → R2) (A : Pair → Pair → R2) : Prop :=
  (∀ u v x, A (u+v) x = A u x + A v x) ∧
  (∀ x v (r : ℝ), A (r • v) x = r • A v x) ∧
  (∀ v, regular (A v)) ∧
  (∀ v x, (A v x)ᴴ = -A v x) ∧
  (∀ a x v, diff (D a) x v + A v (x+displacement a)*D a x = D a x*A v x)

structure Change (T : Period → Pair → R2) (g : Pair → R2)
    (L : LatticeMap) (p q : ℤ) : Prop where
  analyticData : ∀ a, analytic (T a)
  smoothGauge : regular g
  nondegenerate : ∀ x, IsUnit (g x)
  commutes : ∀ a z, T a z*g z = g (z+displacement a)*transition L p q a z
  law : ∀ a b z, transition L p q (a+b) z =
    transition L p q a (z+displacement b)*transition L p q b z
  metric : ∀ a z, (transition L p q a z)ᴴ * transition L p q a z = 1

theorem characterSmooth (L : LatticeMap) (p : ℤ) (a : Period) :
    ContDiff ℝ ∞ (chi L p a) :=
  (show ContDiff ℝ ∞ (fun z => -(inV L p (displacement a)) z) from
    (inV L p (displacement a)).contDiff.neg).cexp

theorem transitionSmooth (L : LatticeMap) (p q : ℤ) (a : Period) :
    regular (transition L p q a) :=
  diagSmooth (characterSmooth L p a) (characterSmooth L q a)

theorem zeroModel (L : LatticeMap) (p q : ℤ) :
    Compatible (transition L p q) (potential L p q) := by
  refine ⟨?_,?_,?_,fun v x => potentialSkew L p q x v,transitionLaw L p q⟩
  · intro u v x
    rw [potential,potential,potential,scalePlus,etaAddV,etaAddV]
  · intro x v r
    rw [potential,potential,etaScaleV,etaScaleV]
    ext i j
    fin_cases i <;> fin_cases j <;> simp [diag]
  intro v
  exact diagSmooth (inX L p v).contDiff (inX L q v).contDiff

theorem trueModel {T g L p q} (c : Change T g L p q) :
    Compatible (transition L p q) (chern g) := by
  refine ⟨fun _ _ _ => chernAdd _ _ _ _,chernScale g,
    chernRegular g c.smoothGauge c.nondegenerate,fun _ _ => isSkew _,?_⟩
  intro a
  exact frameLaw (displacement a) (c.analyticData a) (transitionSmooth L p q a)
    c.smoothGauge c.nondegenerate (c.commutes a) (c.metric a)
    (fun v x => potentialSkew L p q x v) (transitionLaw L p q a)

theorem original (L : LatticeMap) : Change L.pull (gaugeU L) L 0 1 where
  analyticData a := fromAnalyticOp ((stepAnalytic _).comp L.matrix.contDiff)
  smoothGauge := gaugeUSmooth L
  nondegenerate := workingU L
  commutes a z := by rw [pictureU,unitaryU]
  law := flowU L
  metric a z := by rw [pictureU];exact (turns L a z).1

theorem lifted (L : LatticeMap) : Change L.twist (gaugeV L) L (-2) 2 where
  analyticData a := fromAnalyticOp (L.twistAnalytic a)
  smoothGauge := gaugeVSmooth L
  nondegenerate := workingV L
  commutes a z := by rw [pictureV,unitaryV]
  law := flowV L
  metric a z := by rw [pictureV];exact (turns L a z).2

theorem exactModels (j : Bool) :
    Change (before j).pull (gaugeU (before j)) (before j) 0 1 ∧
    Change (mid j).twist (gaugeV (mid j)) (mid j) (-2) 2 ∧
    Compatible (transition (before j) 0 1) (chern (gaugeU (before j))) ∧
    Compatible (transition (mid j) (-2) 2) (chern (gaugeV (mid j))) ∧
    (∀ v x, gaugeV (mid j) x * mix (chern (gaugeV (mid j))) v x =
      anti (gaugeV (mid j)) x v) ∧
    (∀ x, mixedFlux (normalized (mid j) (-2) x) (normalized (mid j) 2 x) = 16) :=
  ⟨original _,lifted _,trueModel (original _),trueModel (lifted _),
    compatibleFrame _ (workingV _),weightSixteen j⟩

end
end KSSmooth