import KSFullCovTransition

namespace KSCov
open KSLocal KSKoszul
open scoped Matrix Kronecker Manifold ContDiff
noncomputable section

variable {U : Type*} (C : KSKoszul.Chart) (G : U → C.M ≃ₗ[C.R] C.M)

def face (p i : ℕ) : (reps U C).Row p →+ (reps U C).Row (p+1) where
  toFun x w := onBoth (M:=C.M) (R:=C.R) (arrow G ((w ∘ drop i) 0) (w 0)) (x (w ∘ drop i))
  map_zero' := by
    funext w j k
    exact map_zero (arrow G ((w ∘ drop i) 0) (w 0))
  map_add' := by
    intro x y
    funext w j k
    exact map_add (arrow G ((w ∘ drop i) 0) (w 0)) _ _

theorem faces (p i j : ℕ) (h : i ≤ j) (x : (reps U C).Row p) :
    face C G (p+1) (j+1) (face C G p i x) = face C G (p+1) i (face C G p j x) := by
  funext w a b
  have e : ((w ∘ drop (j+1)) ∘ drop i : Fin (p+1) → U) =
      ((w ∘ drop i) ∘ drop j) := by
    funext t
    exact congrArg w (dropDrop h t)
  change arrow G _ _ (arrow G _ _ (x ((w ∘ drop (j+1)) ∘ drop i) a b)) =
     arrow G _ _ (arrow G _ _ (x ((w ∘ drop i) ∘ drop j) a b))
  erw [arrowComp G,arrowComp G,e]

def nerve : Nerve (reps U C) where
  r := face C G
  face := by intro p i j h _ x;exact faces C G p i j h x
  chain := by
    intro p i _ x
    funext w
    exact vertical (arrow G ((w ∘ drop i) 0) (w 0)) C.f C.g (x (w ∘ drop i))
  preserve := by
    intro p i _ n x h w
    exact preserves (arrow G ((w ∘ drop i) 0) (w 0)) n _ (h (w ∘ drop i))

def rows (f : U → C.M) := (reps U C).initial (fun w => f (w 0))

theorem raw (f : U → C.M) (a : C.M)
    (h : ∀ u, combined C.f C.g (f u-G u a)) :
    (nerve C G).cech.compatible (rows C f) := by
  have k : Atlas.single 4 (rows C f) := fun i => endSlot _
  apply ((nerve C G).compatibility _ k).mpr
  intro w
  let x := (w ∘ drop 0) 0
  let y := (w ∘ drop 1) 0
  have e : y = w 0 := rfl
  change combined C.f C.g (arrow G x (w 0) (f x)-arrow G y (w 0) (f y))
  have q : arrow G y (w 0) (f y) = f y := by rw [e,arrowSelf]
  rw [q,←e]
  exact moveZero G x y _ _ a (h x) (h y)

end
end KSCov