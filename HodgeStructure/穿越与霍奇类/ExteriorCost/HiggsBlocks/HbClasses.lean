import HbValue

namespace HiggsBlocks
variable {W Y Z : Type}
variable [AddCommGroup W] [Module ℚ W] [AddCommGroup Y] [Module ℚ Y]
variable [AddCommGroup Z] [Module ℚ Z]
variable {N : Module.End ℚ W} {S : W →ₗ[ℚ] Z} {R : Z →ₗ[ℚ] W × W}
variable {K : Submodule ℚ Z} {hK : K ≤ LinearMap.ker (delta R)}

def row (R : Z →ₗ[ℚ] W × W) (K : Submodule ℚ Z) (h : K ≤ LinearMap.ker (delta R)) :
    (Z ⧸ K) →ₗ[ℚ] W := K.liftQ (delta R) h

def arrow (S : W →ₗ[ℚ] Z) (R : Z →ₗ[ℚ] W × W) (K : Submodule ℚ Z)
    (h : K ≤ LinearMap.ker (delta R)) : Module.End ℚ (Z ⧸ K) :=
  braid (K.mkQ.comp S) (row R K h)

theorem keep (h : K ≤ LinearMap.ker (delta R)) (z : Z) (e : z ∈ K) :
    Twist S R z = z := by
  have t : delta R z = 0 := h e
  rw [Twist,move,t,map_zero,add_zero]

theorem descend (h : K ≤ LinearMap.ker (delta R)) (z : Z) :
    arrow S R K h (K.mkQ z) = K.mkQ (Twist S R z) := by
  rw [arrow,move,Twist,move,map_add]
  rfl

theorem link (h : Slots N S R) (k : K ≤ LinearMap.ker (delta R)) :
    Link N (K.mkQ.comp S) (row R K k) := by
  intro y
  change (R (S y)).1 - (R (S y)).2 = _
  rw [h,cocycle]

end HiggsBlocks
