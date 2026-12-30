import KSFullCSDescend

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy
variable {G : Deck N} {A B : Forms N}

theorem continuousHalf (a : smooth A) (u v w t : V) :
    Continuous (fun x => half A x u v w t) :=
  (((smoothPair (a.curve u v) (a.curve w t)).continuous).sub
     (smoothPair (a.curve u w) (a.curve v t)).continuous).add
     (smoothPair (a.curve u t) (a.curve v w)).continuous

theorem Descends.continuous (a : Descends G A) (i j k l : C) :
    Continuous (fun x => curv (colours A) x i j k l) := by
  have z := (localProj (N:=C)).isOpenMap.isQuotientMap localProj.continuous KSTorus.lift
  refine z.continuous_iff.mpr ?_
  change Continuous (fun x => curv (colours A) (proj x) i j k l)
  simp only [a.projection,value a.smoothness a.metric]
  exact continuousHalf a.smoothness _ _ _ _

theorem transfer (a : Descends G A) (b : Descends G B) {t : ℝ}
    (h : represents (curv (colours A)) t) :
    represents (curv (colours B)) t :=
  changeConnection h b.continuous (transgression b a)

theorem recordedChange (a : Descends G A) (b : Descends G B) {t : ℝ}
    (h : represents (curv (colours A)) t) :
    recorded (haar C) (curv (colours B)) (proportional t) :=
  coefficients (transfer a b h)

attribute [local irreducible] KSEnergy.faithful KSEnergy.hyper
set_option maxRecDepth 4000 in
theorem energyTransfer (a : Descends G A) (b : Descends G B) {t : ℝ}
    (h : represents (curv (colours A)) t)
    {p q z : VR} (fr : (fibre ℝ).frame p q z)
    (g : faithful ((fibre ℝ).metric p q z))
    (sol : ∀ x, hyper ((fibre ℝ).rotation p q) ((fibre ℝ).invPlane z) (colours B x)) :
    HasValue (haar C) (fun x => intensity ((fibre ℝ).metric p q z) (colours B x))
      (4096000*t) :=
  (calibration (F:=fun x => colours B x) (L:=fun _ => Colour N) (recordedChange a b h) fr g (fun x => skewForms B (chosen x))).mp sol

end
end KSChern
