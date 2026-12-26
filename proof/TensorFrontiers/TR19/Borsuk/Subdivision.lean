module

public import TensorFrontiers.TR19.Borsuk.Deletion

/-! Subdivision by taking a cone on the subdivided boundary. The index is the number of vertices. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TensorFrontiers.TR19.Borsuk

variable {X : Type} (c : List X → X)

def subdivide : ℕ → Cochain X → Cochain X
  | 0, g => g
  | k+1, g => fun l =>
    match l with
    | [] => g []
    | x::xs => cob (subdivide k (push (c (x::xs)) g)) (x::xs)

theorem subdivide_cons (k : ℕ) (g : Cochain X) (x : X) (xs : List X) :
    subdivide c (k+1) g (x::xs) =
    cob (subdivide c k (push (c (x::xs)) g)) (x::xs) := rfl

theorem subdivide_add (k : ℕ) (g h : Cochain X) :
    subdivide c k (g+h) = subdivide c k g + subdivide c k h := by
  induction k generalizing g h with
  | zero => rfl
  | succ k ih =>
    funext l
    cases l with
    | nil => rfl
    | cons x xs =>
      simp only [Pi.add_apply,subdivide_cons,push_add,ih,cob_add]

theorem subdivide_cob (k : ℕ) (g : Cochain X) :
    subdivide c (k+1) (cob g) = cob (subdivide c k g) := by
  induction k generalizing g with
  | zero =>
    funext l
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [subdivide_cons,push_cob]
      simp only [subdivide,cob_add,cob_cob,add_zero]
  | succ k ih =>
    funext l
    cases l with
    | nil => rfl
    | cons x xs =>
      rw [subdivide_cons,push_cob,subdivide_add,cob_add,ih,cob_cob,add_zero]

def refineN (k : ℕ) : ℕ → Cochain X → Cochain X
  | 0, g => g
  | r+1, g => subdivide c k (refineN k r g)

theorem refineN_add (k r : ℕ) (g h : Cochain X) :
    refineN c k r (g+h) = refineN c k r g + refineN c k r h := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [refineN,ih,subdivide_add]

theorem refineN_cob (k r : ℕ) (g : Cochain X) :
    refineN c (k+1) r (cob g) = cob (refineN c k r g) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [refineN,ih,subdivide_cob]

theorem refineN_single (h : ∀ x, c [x] = x)
    (r : ℕ) (g : Cochain X) (x : X) : refineN c 1 r g [x] = g [x] := by
  induction r with
  | zero => rfl
  | succ r ih =>
    rw [refineN,subdivide_cons,h]
    simp only [cob_cons,cob_nil,add_zero]
    exact ih

variable [Neg X] (ha : ∀ l, c (l.map Neg.neg) = -c l)

include ha in
theorem subdivide_antipode (k : ℕ) (g : Cochain X) :
    subdivide c k (antipode g) = antipode (subdivide c k g) := by
  induction k generalizing g with
  | zero => rfl
  | succ k ih =>
    funext l
    cases l with
    | nil => rfl
    | cons x xs =>
      change _ = subdivide c (k+1) g ((-x)::xs.map Neg.neg)
      rw [subdivide_cons,subdivide_cons,push_antipode,ih,← antipode_cob,
        ← ha (x::xs)]
      rfl

include ha in
theorem refineN_antipode (k r : ℕ) (g : Cochain X) :
    refineN c k r (antipode g) = antipode (refineN c k r g) := by
  induction r with
  | zero => rfl
  | succ r ih => simp only [refineN,ih,subdivide_antipode c ha]

end TensorFrontiers.TR19.Borsuk
