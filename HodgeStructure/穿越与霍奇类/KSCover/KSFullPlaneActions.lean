import KSFullPlaneCompare

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane downstairs)
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]
variable (T : Data A)

theorem inflateAlt (p i : ℕ) (x : (downstairs A).Row p) :
    inflate (p+1) (T.nerve.alt p i x) = (nerve T).alt p i (inflate p x) := by
  unfold Nerve.alt
  split
  · exact inflateFace _ _ _ _
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_neg,inflateFace]

theorem restrictAlt (p i : ℕ) (x : (grid A).Row p) :
    restrict (p+1) ((nerve T).alt p i x) = T.nerve.alt p i (restrict p x) := by
  unfold Nerve.alt
  split
  · exact restrictFace _ _ _ _
  rw [AddMonoidHom.neg_apply,AddMonoidHom.neg_apply,map_neg,restrictFace]

theorem inflateHorizontal (p : ℕ) (x : (downstairs A).Row p) :
    inflate (p+1) (T.nerve.horizontal p x) = (nerve T).horizontal p (inflate p x) := by
  rw [Nerve.horizontal,Nerve.horizontal,Nerve.applySlice,Nerve.applySlice,map_sum]
  exact Finset.sum_congr rfl fun i _ => inflateAlt _ _ _ _

theorem restrictHorizontal (p : ℕ) (x : (grid A).Row p) :
    restrict (p+1) ((nerve T).horizontal p x) = T.nerve.horizontal p (restrict p x) := by
  rw [Nerve.horizontal,Nerve.horizontal,Nerve.applySlice,Nerve.applySlice,map_sum]
  exact Finset.sum_congr rfl fun i _ => restrictAlt _ _ _ _

def up : (downstairs A).Total →+ (grid A).Total where
  toFun x p := inflate p (x p)
  map_zero' := rfl
  map_add' _ _ := rfl

def down : (grid A).Total →+ (downstairs A).Total where
  toFun x p := restrict p (x p)
  map_zero' := rfl
  map_add' _ _ := rfl

theorem retract (x : (downstairs A).Total) : down (up x) = x := rfl

theorem upDelta (x : (downstairs A).Total) :
    up (T.nerve.delta x) = (nerve T).delta (up x) := by
  funext p
  cases p with
  | zero => rfl
  | succ p =>
    change inflate (p+1) (Atlas.sign (T.nerve.horizontal p (x p))) =
      Atlas.sign ((nerve T).horizontal p (inflate p (x p)))
    rw [←inflateHorizontal]
    rfl

theorem downDelta (x : (grid A).Total) :
    down ((nerve T).delta x) = T.nerve.delta (down x) := by
  funext p
  cases p with
  | zero => rfl
  | succ p =>
    change restrict (p+1) (Atlas.sign ((nerve T).horizontal p (x p))) =
      Atlas.sign (T.nerve.horizontal p (restrict p (x p)))
    rw [←restrictHorizontal]
    rfl

end
end KSPlane