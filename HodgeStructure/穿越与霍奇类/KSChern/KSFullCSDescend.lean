import KSFullCSDeck

namespace KSChern
open KSFull KSClifford KSTorus Finset
open scoped Matrix Matrix.Norms.Operator ContDiff
noncomputable section

variable {N : Type*} [Fintype N] [DecidableEq N]

open KSEnergy
variable {G : Deck N} {A B R : Forms N}

theorem Descends.invariance (a : Descends G A) (x : V) (n : C → ℤ) (u v w t : V) :
    half A (x+lattice n) u v w t = half A x u v w t := by
  rw [half,half]
  have k (i j k l) := conjugatePair (G.invertible n x) (a.covariance n i j x) (a.covariance n k l x)
  rw [k,k,k]

theorem Descends.periodicFour (a : Descends G A) (x : V) (n : C → ℤ) :
    uSquare (forms A (x+lattice n)) = uSquare (forms A x) := by
  funext i j k l
  rw [value a.smoothness a.metric,value a.smoothness a.metric,a.invariance]

theorem periodicThree (a : Descends G A) (b : Descends G B) (r : Descends G R) :
    periodic (triForm (A-B) r.smoothness) := by
  intro x n
  apply ContinuousAlternatingMap.ext
  intro v
  change triangle (A-B) R (v 0) (v 1) (v 2) (x+lattice n) =
    triangle (A-B) R (v 0) (v 1) (v 2) x
  have k (i j l) := conjugatePair (G.invertible n x) (differenceDeck a b n i x)
    (r.covariance n j l x)
  rw [triangle,k,k,k,triangle]

theorem periodicPrimitive (a : Descends G A) (b : Descends G B) :
    periodic (primitive a.smoothness b.smoothness) := by
  intro x n
  simp only [primitive,Pi.smul_apply,Pi.add_apply,periodicThree a b a x n,periodicThree a b b x n,
    periodicThree a b (a.mid b) x n]

def chosen (t : T C) : V := Classical.choose (KSTorus.lift t)
theorem projects (t : T C) : proj (chosen t) = t := Classical.choose_spec (KSTorus.lift t)

def colours (A : Forms N) (t : T C) (i : Colour N) := forms A (chosen t) i

theorem Descends.projection (a : Descends G A) (x : V) :
    curv (colours A) (proj x) = uSquare (forms A x) := by
  have k : proj (chosen (proj x) - x) = 0 := by rw [map_sub,projects,sub_self]
  obtain ⟨n,e⟩ := (kernelProj _).mp k
  change uSquare (forms A (chosen (proj x))) = _
  rw [←a.periodicFour x n,e,add_sub_cancel]

theorem transgression (a : Descends G A) (b : Descends G B) :
    homologous (curv (colours A)) (curv (colours B)) := by
  refine ⟨primitive a.smoothness b.smoothness,
    (smoothPrimitive a.smoothness b.smoothness).of_le (by simp),periodicPrimitive a b,?_⟩
  intro x v
  rw [exactChange,a.projection,b.projection,fullRead a.smoothness a.metric,
    fullRead b.smoothness b.metric]

end
end KSChern
