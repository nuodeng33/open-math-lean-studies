import KSFullDeckSimplices

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def downstairs (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] : Atlas where
  I := Cell
  loc _ _ := localChart A

namespace Data
variable (T : Data A)

def face (p i : ℕ) : (downstairs A).Row p →+ (downstairs A).Row (p+1) where
  toFun x w := T.lifted (tag w i) (x (erase w i))
  map_zero' := by
    funext w j k
    exact map_zero (T.move (tag w i))
  map_add' := by
    intro x y
    funext w j k
    exact map_add (T.move (tag w i)) _ _

theorem facePair (p i j : ℕ) (h : i ≤ j) (x : (downstairs A).Row p) :
    T.face (p+1) (j+1) (T.face p i x) = T.face (p+1) i (T.face p j x) := by
  funext w u v
  change T.move (tag w (j+1)) (T.move (tag (erase w (j+1)) i)
      (x (erase (erase w (j+1)) i) u v)) =
    T.move (tag w i) (T.move (tag (erase w i) j) (x (erase (erase w i) j) u v))
  erw [successive,successive,dropSame w h,shiftSame w h]

def nerve : Nerve (downstairs A) where
  r := T.face
  face := by intro p i j h _ x;exact T.facePair p i j h x
  chain := by
    intro p i _ x
    funext w
    exact T.vertical (tag w i) (x (erase w i))
  preserve := by
    intro p i _ n x h w
    exact T.preserves (tag w i) _ (h (erase w i))

def fixedClass (F : Sec A) :=
  ∀ a z, plane z → T.frame a z (F.val (shift a z)) = F.val z

def leading (F : Sec A) := (downstairs A).initial (fun _ => F)

theorem zeroFaces (F : Sec A) (w : Cell 1) :
    T.nerve.r 0 0 (leading F) w 3 3 - T.nerve.r 0 1 (leading F) w 3 3 =
      T.move (w.val 1) F - F := by
  change T.move (tag w 0) F - T.move (tag w 1) F = _
  rw [firstTag,lastTag,moveZero]

theorem compatible (F : Sec A) :
    T.nerve.cech.compatible (leading F) ↔ T.fixedClass F := by
  rw [T.nerve.compatibility (leading F) (fun _ => endSlot F)]
  constructor
  · intro h a z k
    have w := h (pair a)
    erw [T.zeroFaces] at w
    exact (distinct _ _).mp w z k
  intro h w
  erw [T.zeroFaces]
  exact (distinct _ _).mpr (h _)

end Data

end
end KSDeck