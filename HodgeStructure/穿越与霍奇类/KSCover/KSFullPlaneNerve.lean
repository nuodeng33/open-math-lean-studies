import KSFullPlaneCells

namespace KSPlane
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSDeck (Γ V I Sec Data plane)

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable [FiniteDimensional ℂ A]

def grid (A : Type) [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A] : Atlas where
  I p := Γ × Cell p
  loc _ _ := KSDeck.localChart A

variable (T : Data A)

def reindex {p : ℕ} (w : Γ × Cell (p+1)) (i : ℕ) : Γ × Cell p :=
  (w.1 + (tag w.2 i).1,erase w.2 i)

def jump {p : ℕ} (w : Γ × Cell (p+1)) (i : ℕ) := (tag w.2 i).2

theorem nextPair {p : ℕ} (w : Γ × Cell (p+2)) {i j : ℕ} (h : i ≤ j) :
    reindex (reindex w (j+1)) i = reindex (reindex w i) j := by
  apply Prod.ext
  · change w.1 + _ + (tag (erase w.2 (j+1)) i).1 =
      w.1 + _ + (tag (erase w.2 i) j).1
    rw [add_assoc w.1,add_assoc w.1]
    exact congrArg (w.1 + ·) (congrArg Prod.fst (shiftSame w.2 h))
  exact dropSame w.2 h

theorem jumpPair {p : ℕ} (w : Γ × Cell (p+2)) {i j : ℕ} (h : i ≤ j) :
    jump w (j+1) + jump (reindex w (j+1)) i = jump w i + jump (reindex w i) j :=
  congrArg Prod.snd (shiftSame w.2 h)

def face (p i : ℕ) : (grid A).Row p →+ (grid A).Row (p+1) where
  toFun x w := T.lifted (jump w i) (x (reindex w i))
  map_zero' := by
    funext w j k
    exact map_zero (T.move (jump w i))
  map_add' := by
    intro x y
    funext w j k
    exact map_add (T.move (jump w i)) _ _

theorem facePair (p i j : ℕ) (h : i ≤ j) (x : (grid A).Row p) :
    face T (p+1) (j+1) (face T p i x) = face T (p+1) i (face T p j x) := by
  funext w u v
  change T.move (jump w (j+1)) (T.move (jump (reindex w (j+1)) i)
      (x (reindex (reindex w (j+1)) i) u v)) =
    T.move (jump w i) (T.move (jump (reindex w i) j) (x (reindex (reindex w i) j) u v))
  erw [Data.successive,Data.successive,nextPair w h,jumpPair w h]

def nerve : Nerve (grid A) where
  r := face T
  face := by intro p i j h _ x;exact facePair T p i j h x
  chain := by
    intro p i _ x
    funext w
    exact T.vertical (jump w i) (x (reindex w i))
  preserve := by
    intro p i _ n x h w
    exact T.preserves (jump w i) _ (h (reindex w i))

end
end KSPlane