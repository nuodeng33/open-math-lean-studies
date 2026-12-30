import KSFullRatSpecial

namespace KSGram
open KSFull KSClifford KSTorus KSEnergy Finset
open scoped Matrix Manifold ContDiff
noncomputable section

variable {u v : V6}

theorem Ortho.sharedIntegral (o : Ortho u v) (a : QRay u) (b : QRay v) :
    effective (shared A B (negVec u) (negVec v)) := by
  refine byRescaling (w:=fun i => (weights i:ℚ)) (fun _ h => sharedScale h) (qPieces a b)
    o.commonPieces ?_ ?_
  · intro i r hr
    exact mul_pos (by exact_mod_cast weightsPos i) hr
  simpa only [Rat.cast_natCast] using o.decomposition

theorem Ortho.sharedLines (o : Ortho u v) (a : QRay u) (b : QRay v) :
    ∃ (I : Type) (_inst : Fintype I) (Z : I → KSFull.Mat) (g : I → ℚ),
      (∀ i, 0 < g i) ∧
      (∑ i, (g i:ℝ) • sq4 (overR (Z i))) = zL ℝ ∧
      ∀ x y n : VR, ∀ t : (fibre ℝ).frame x y n, tail6 x ∈ pairSpace u v →
      tail6 y ∈ pairSpace u v → tail6 n ∈ pairSpace u v →
      (∀ i, descends (endMark x y t.1) (Z i) ∧
      primitive ((fibre ℝ).rotation x y) ((fibre ℝ).invPlane n) (overR (Z i))) ∧
      ∑ i, (g i:ℝ) * energy ((fibre ℝ).metric x y n) (overR (Z i)) = 4096000 := by
  obtain ⟨I,inst,F,g,f,e⟩ := o.sharedIntegral a b
  choose Z r using fun i => (f i).2.1
  have k (i) : shared A B (negVec u) (negVec v) (overR (Z i)) := by rw [←r]; exact (f i).1
  simp only [r] at e
  refine ⟨I,inst,Z,g,fun i => (f i).2.2,e,?_⟩
  intro x y n t v₁ v₂ v₃
  have p (i) := sharedPrimitive (k i) v₁ v₂ v₃ t
  refine ⟨fun i => ⟨descent ((overPair (k i)).atPoint t.1 v₁ v₂),p i⟩,?_⟩
  have m (i) : chargeMap ((fibre ℝ).invPlane n) (sq4 (overR (Z i))) =
      -2 * energy ((fibre ℝ).metric x y n) (overR (Z i)) := by
    have j := ((fibre ℝ).matched t).decomposition _ (k i).1
    rw [(p i).1,(p i).2,sub_self,energyZero] at j
    change charge (sq4 (overR (Z i))) ((fibre ℝ).invPlane n) = _
    linarith
  have d : chargeMap ((fibre ℝ).invPlane n) (zL ℝ) = -8192000 := chargeExact n t.2.1
  rw [←e,map_sum] at d
  have h : -2 * (∑ i, (g i:ℝ) * energy ((fibre ℝ).metric x y n) (overR (Z i))) = -8192000 := by
    rw [←d,mul_sum]
    apply sum_congr rfl
    intro i _
    rw [map_smul,smul_eq_mul,m,mul_left_comm]
  linarith

end
end KSGram
