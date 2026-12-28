module

public import BCScalar.Fiber

/-! PAIR-CHARTS. Equation (10) and its full affine version for B and C in ordinary Euclidean coordinates. -/
@[expose] public section
namespace MultiplicationBudget.BCScalar
open Filter Topology Set ABCCommon Polynomial PairPrefix
noncomputable section

open Metric

lemma shift_distance (x y z : Coefficients) :
    dist (x-y) z = dist x (y+z) := by
  rw [dist_eq_norm,dist_eq_norm,sub_sub]

theorem fiber_lower {ι : Type} (y : Coefficients) (p : ι → Coefficients)
    (v : ι → Set Coefficients) (h : (fiber p v).Nonempty) (hv : ∀ i, (v i).Nonempty) :
    IsGLB (range (fun i => infDist (y-p i) (v i))) (infDist y (fiber p v)) := by
  constructor
  · rintro _ ⟨i,rfl⟩
    apply (le_infDist (hv i)).mpr
    intro w hw
    rw [shift_distance]
    exact infDist_le_dist_of_mem (show p i+w ∈ fiber p v from ⟨i,w,hw,rfl⟩)
  intro d hd
  apply (le_infDist h).mpr
  rintro _ ⟨i,w,hw,rfl⟩
  rw [←shift_distance]
  exact (hd (mem_range_self i)).trans (infDist_le_dist_of_mem hw)

/-- The two centered scalar games, without moving the target. -/
theorem centered_formula (s : Kind) (y : Coefficients) :
    infDist y (closure (raw s)) =
      ⨅ x : Candidate s, infDist (y-coeffs (x.G*x.D)) (oldSpace x 0) := by
  have h := centered_nonempty s
  rw [centered_fibers] at h
  rw [←centered_closure,infDist_closure,centered_fibers]
  exact (fiber_lower _ _ _ h (fun x => old_nonempty x 0)).sInf_eq.symm

/-- Arbitrary nonzero scale and real translation. The varying old space is
translated along with the product. No compactness assumption on the inverse. -/
theorem distance_formula (s : Kind) (y : Coefficients) :
    infDist y (closure (outputs s)) =
      ⨅ z : Affine s, infDist (y-product z.x z.a z.t) (oldSpace z.x z.t) := by
  have h := full_nonempty s
  rw [full_fibers] at h
  rw [←full_closure,infDist_closure,full_fibers]
  exact (fiber_lower _ _ _ h (fun z => old_nonempty z.x z.t)).sInf_eq.symm

theorem path_distance (s : Kind) (y : Coefficients) :
    infDist y (outputs s) =
      ⨅ z : Affine s, infDist (y-product z.x z.a z.t) (oldSpace z.x z.t) := by
  rw [←infDist_closure,distance_formula]

end
end MultiplicationBudget.BCScalar
