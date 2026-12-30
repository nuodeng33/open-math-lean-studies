import KSFullHeightLinear

namespace KSHeight
open KSSeed KSOuter KSOuter.Atlas Filter Topology Bundle
open scoped Matrix Manifold ContDiff
noncomputable section

variable {I J B : Type*} [Fintype B] [Fintype I] [DecidableEq I] [Fintype J] [DecidableEq J]
    (F : I → Slot B) (H : J → Slot B) (L M : Multiplier B)

def localArrow (G : Base B → Rect I J) (i x : Base B) : Rect I J :=
  total H M (change x i x) (chart x x)*G x*total F L (change i x x) (chart i x)

def lifted (G : Base B → Rect I J) (z : Ambient B) : Rect I J :=
  total H M (-start z) (chart (project z) (project z)) *
    G (project z) * total F L (start z) z

theorem pullSquare (G : Base B → Rect I J) (a : KSOuter.Lattice B) (z : Ambient B) :
    lifted F H L M G (z+embed a)*total F L a z =
      total H M a z * lifted F H L M G z := by
  have b := startAdd z a
  have c : -start (z+embed a) = a+(-start z) := by rw [←b];abel
  have d : chart (project z) (project z)+embed (-start z) = z := by
    have k : embed (-start z)+embed (start z) = 0 := by
      rw [←embedAdd,neg_add_cancel,embedZero]
    rw [eq_neg_of_add_eq_zero_left k,first]
    abel
  rw [lifted,lifted,projectLattice,c,Atlas.plus,d,Matrix.mul_assoc,←Atlas.plus,b]
  simp only [Matrix.mul_assoc]

theorem identityChart (G : Base B → Rect I J) (p : Ambient B) :
    ∀ᶠ z in 𝓝 p, lifted F H L M G z =
      total H M (-start p) (z+embed (start p)) *
        localArrow F H L M G (project p) (project z) * total F L (start p) z := by
  filter_upwards [inChart p,startsNear p,near p] with z hz a b
  have d : project z ∈ domain (project p) (project z) := ⟨hz,central _⟩
  have e : -start z = -start p+change (project z) (project p) (project z) := by
    rw [negative d,←a]
    abel
  have t : project z ∈ domain (project z) (project p) := ⟨d.2,d.1⟩
  rw [lifted,e,Atlas.plus,moving t,add_sub_cancel,←a,Atlas.plus,localArrow,b]
  simp only [Matrix.mul_assoc]

theorem liftInjective (G : Base B → Rect I J) (p : Ambient B)
    (k : Function.Injective (G (project p)).mulVec) :
    Function.Injective (lifted F H L M G p).mulVec := by
  intro x y e
  simp only [lifted,←Matrix.mulVec_mulVec] at e
  exact invertible F L _ _ (k (invertible H M _ _ e))

abbrev MapFibre (x : Base B) := (bundle F L).Fiber x →L[ℂ] (bundle H M).Fiber x

def arrowSection (G : Base B → Rect I J) (x : Base B) :
    TotalSpace (Map I J) (MapFibre F H L M) := ⟨x,op (G x)⟩

theorem arrowCoordinates (G : Base B → Rect I J) {i x : Base B} (h : x ∈ (chart i).source) :
    ContinuousLinearMap.inCoordinates (Atlas.Column I) (bundle F L).Fiber
      (Atlas.Column J) (bundle H M).Fiber i x i x (op (G x)) =
    op (localArrow F H L M G i x) := by
  let V := bundle F L
  let W := bundle H M
  have a : x ∈ V.baseSet (V.indexAt i) := h
  have b : x ∈ W.baseSet (W.indexAt i) := h
  rw [V.inCoordinates_eq W _ a b,localArrow,before,after]
  rfl

end
end KSHeight