import KSFullVeilWindow

namespace KSVeil
open KSSeed KSOuter Finset
open scoped Matrix Manifold ContDiff
noncomputable section

theorem stageTranslate (j : Bool) (s : Vertex) (a : Grid) (x t : Space) :
    stage j s a (x+t) = stage j s a x + (stage j s a t-stage j s a 0) := by
  simp only [stage,signedSum,entry,map_add,map_zero,phaseSplit,turnAdd,turnSub,
             sum_add_distrib,sum_sub_distrib]

theorem stageLinear (j : Bool) (s : Vertex) (a b : Grid) (x : Space) :
    stage j s (a+b) x - stage j s (a+b) 0 =
      (stage j s a x - stage j s a 0) + (stage j s b x - stage j s b 0) := by
  simp only [stage,signedSum,entry,map_add,map_zero,←sum_sub_distrib,←sum_add_distrib]
  refine sum_congr rfl fun i _ => ?_
  rw [←turnSub,phaseAdd,turnAdd,turnSub,turnSub]

def missing (j : Bool) (s : Vertex) (a : Grid) (x : Space) :=
  stage j 0 a x - stage j s a x

def price (j : Bool) (s : Vertex) (t : Space) : Grid →+ ℂ :=
  AddMonoidHom.mk' (fun a => missing j s a t-missing j s a 0) (by
    intro a b
    simp only [missing]
    linear_combination stageLinear j 0 a b t - stageLinear j s a b t)

theorem exactShift (j : Bool) (s : Vertex) (t x : Space) (a : Grid)
    (p : (vertex j s).admissible a) (h : (vertex j s).onSupport t x) :
    price j s t a+stage j s a x = stage j 0 a x := by
  have f (k : Vertex) := stageTranslate j k a (x-t) t
  simp only [sub_add_cancel] at f
  change (stage j 0 a t-stage j s a t)-(stage j 0 a 0-stage j s a 0)+_ = _
  linear_combination f s - f 0 + onTangent j s t x a p h

theorem trivialFirst (j : Bool) (t : Space) : price j 0 t = 0 := by
  apply AddMonoidHom.ext
  intro a
  change missing j 0 a t-missing j 0 a 0 = 0
  simp [missing]

theorem trivialSecond (j : Bool) (t : Space) : price j 1 t = 0 := by
  apply AddMonoidHom.ext
  intro a
  change missing j 1 a t-missing j 1 a 0 = 0
  simp [missing,commonBoth]

end
end KSVeil