module

public import OrderedB.Local
public import OrderedB.OffPoint
public import OrderedB.SlicePoint

/-! Two full Jacobians of the raw map, measured in the coefficient basis. -/
@[expose] public section
namespace MultiplicationBudget.OrderedB
open Filter Topology Polynomial Chart
noncomputable section
set_option maxRecDepth 48000
set_option maxHeartbeats 2000000

theorem sample_mod (b : Bool) :
    (sampleJac b (ZMod 101)).det = if b then 7 else 28 := by
  cases b
  · exact OffPoint.sampled
  · exact SlicePoint.sampled

theorem sample_unit (b : Bool) : IsUnit (sampleJac b (ZMod 101)).det := by
  rw [sample_mod]
  apply isUnit_iff_exists_inv.mpr
  refine ⟨if b then 29 else 83,?_⟩
  cases b <;> decide +kernel

theorem vand_map {K : Type*} [CommRing K] :
    (Int.castRingHom K).mapMatrix (vand ℤ) = vand K := by
  ext i j
  simp [vand,Matrix.vandermonde_apply]

set_option maxRecDepth 90000 in
set_option maxHeartbeats 12000000 in
theorem grid_mod : (vand (ZMod 101)).det = 87 := by
  rw [vand,Matrix.det_vandermonde]
  decide +kernel

def determinant (b : Bool) :=
  (LinearMap.toMatrix' (fderiv ℝ (outputs b) 0).toLinearMap).det

def Reduces (d : ℝ) (r : ZMod 101) : Prop :=
  ∃ a b : ℤ, (b:ZMod 101) ≠ 0 ∧ (b:ℝ)*d = a ∧ (a:ZMod 101) = b*r

theorem residue (b : Bool) : Reduces (determinant b) (if b then 50 else 99) := by
  have h₁ : ((vand ℤ).det:ZMod 101) = 87 := by
    change (Int.castRingHom (ZMod 101)) _ = _
    rw [RingHom.map_det,vand_map,grid_mod]
  have h₂ : ((sampleJac b ℤ).det:ZMod 101) = if b then 7 else 28 := by
    change (Int.castRingHom (ZMod 101)) _ = _
    rw [RingHom.map_det,sample_map,sample_mod]
  refine ⟨(sampleJac b ℤ).det,(vand ℤ).det,by rw [h₁]; decide +kernel,?_,?_⟩
  · change (Int.castRingHom ℝ) _ * _ = (Int.castRingHom ℝ) _
    rw [RingHom.map_det,vand_map,RingHom.map_det,sample_map,(strict_matrix b).2,Matrix.det_mul]
    rfl
  · rw [h₁,h₂]
    cases b <;> decide +kernel

theorem certificate (b : Bool) :
    determinant b ≠ 0 ∧ Reduces (determinant b) (if b then 50 else 99) ∧
    Set.range (outputs b) ∈ 𝓝 (outputs b 0) :=
  ⟨regular b (sample_unit b),residue b,near_zero b (sample_unit b)⟩

end
end MultiplicationBudget.OrderedB
