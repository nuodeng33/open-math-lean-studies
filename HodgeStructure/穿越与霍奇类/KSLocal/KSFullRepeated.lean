import KSFullCech

namespace KSKoszul
variable {A : Atlas} (N : Nerve A)

def Nerve.restricts (a : A.Row 0) :=
   ∀ i, combined (A.loc 1 i).f (A.loc 1 i).g
    (N.r 0 0 a i 3 3 - N.r 0 1 a i 3 3)

theorem Nerve.compatibility (a : A.Row 0) (h : Atlas.single 4 a) :
    N.cech.compatible a ↔ N.restricts a := by
  unfold Descent.compatible restricts
  rw [N.firstOverlap a h]
  rfl

theorem Nerve.localToCech (a : A.Row 0) (h : Atlas.single 4 a) :
    (∃ x, N.cech.Cycle x ∧ x 0 = a) ↔ N.restricts a :=
  (N.cech.extend a h).trans (N.compatibility a h)

def drop {p : ℕ} (i : ℕ) (t : Fin (p+1)) : Fin (p+2) :=
  ⟨if t.val < i then t.val else t.val+1,by split <;> omega⟩

theorem dropDrop {p i j : ℕ} (h : i ≤ j) (t : Fin (p+1)) :
    drop (j+1) (drop i t) = drop i (drop j t) := by
  apply Fin.ext
  simp only [drop]
  split_ifs <;> omega

def reps (U : Type*) (C : Chart) : Atlas where
  I p := Fin (p+1) → U
  loc _ _ := C

def delete (U : Type*) (C : Chart) (p i : ℕ) :
    (reps U C).Row p →+ (reps U C).Row (p+1) where
  toFun x w := x (w ∘ drop i)
  map_zero' := rfl
  map_add' _ _ := rfl

/-- The actual alternating Čech complex of a repeated affine chart,
with an arbitrary label set and arbitrarily deep overlaps. -/
def repetition (U : Type*) (C : Chart) : Nerve (reps U C) where
  r := delete U C
  face := by
    intro p i j h _ x
    funext w
    change x ((w ∘ drop (j+1)) ∘ drop i) = x ((w ∘ drop i) ∘ drop j)
    have e : ((w ∘ drop (j+1)) ∘ drop i : Fin (p+1) → U) =
        ((w ∘ drop i) ∘ drop j) := by
      funext t
      exact congrArg w (dropDrop h t)
    rw [e]
  chain := fun _ _ _ _ => rfl
  preserve := fun _ _ _ _ _ h _ => h _

theorem repetitionTest {U : Type*} {C : Chart} {a : (reps U C).Row 0}
    (h : ∀ i j, combined C.f C.g (@Sub.sub C.M _ (a i 3 3) (a j 3 3))) :
    (repetition U C).restricts a :=
  fun w => h (w ∘ drop 0) (w ∘ drop 1)

end KSKoszul

namespace KSLocal.Cover
open KSKoszul

def repeated (U : Type*) (D : Domain) : Cover where
  index p := Fin (p+1) → U
  patch _ _ := D

end KSLocal.Cover
