import JetLiftStrata

namespace JetLift

/-- H is the all-negative part of the target, K its full inverse image.
No division on K or the adjacent groups is assumed. -/
structure Diagram (I K H J : Type*) [AddCommGroup I] [AddCommGroup K]
    [AddCommGroup H] [AddCommGroup J] (N r : ℕ) where
  inc : I →+ K
  ch : K →+ H
  bd : H →+ J
  left : ∀ x, ch x = 0 → ∃ a, inc a = x
  right : ∀ y, bd y = 0 → ∃ x, ch x = y
  a : I →+ I
  b : K →+ K
  c : H →+ H
  d : J →+ J
  squareL : ∀ x, inc (a x) = b (inc x)
  squareM : ∀ x, ch (b x) = c (ch x)
  squareR : ∀ y, bd (c y) = d (bd y)
  eigen : ∀ y, c y = N • y
  divide : H →+ H
  rightInv : ∀ y, N^r • divide y = y
  leftInv : ∀ y, divide (N^r • y) = y

variable {I K H J : Type*} [AddCommGroup I] [AddCommGroup K]
    [AddCommGroup H] [AddCommGroup J] {N r : ℕ} (T : Diagram I K H J N r)

structure Vanish (T : Diagram I K H J N r) : Prop where
  before : ∀ i, step T.a r i = 0
  after : ∀ j, step T.d r j = 0

theorem boundary_zero (V : Vanish T) (y : H) : T.bd y = 0 := by
  have h := step_natural T.c T.d T.bd T.squareR r (T.divide y)
  rw [step_scalar T.c N T.eigen,T.rightInv,V.after] at h
  exact h

theorem onto (V : Vanish T) : Function.Surjective T.ch :=
  fun y => T.right y (boundary_zero T V y)

theorem kernel_killed (V : Vanish T) (x : K) (hx : T.ch x = 0) :
    step T.b r x = 0 := by
  obtain ⟨i,rfl⟩ := T.left x hx
  rw [← step_natural T.a T.b T.inc T.squareL,V.before,map_zero]

theorem independent (V : Vanish T) {x y : K} (h : T.ch x = T.ch y) :
    step T.b r x = step T.b r y := by
  apply sub_eq_zero.mp
  rw [← map_sub]
  exact kernel_killed T V _ (by rw [map_sub,h,sub_self])

theorem scale_image (x : K) :
    T.ch (step T.b r x) = N^r • T.ch x := by
  rw [step_natural T.b T.c T.ch T.squareM,step_scalar T.c N T.eigen]

noncomputable def pick (V : Vanish T) (y : H) : K :=
  Classical.choose (onto T V (T.divide y))

theorem pick_spec (V : Vanish T) (y : H) : T.ch (pick T V y) = T.divide y :=
  Classical.choose_spec (onto T V (T.divide y))

noncomputable def split (V : Vanish T) : H →+ K where
  toFun y := step T.b r (pick T V y)
  map_zero' := kernel_killed T V _ (by rw [pick_spec,map_zero])
  map_add' := by
    intro x y
    rw [← map_add]
    apply independent T V
    rw [pick_spec,map_add,map_add,pick_spec,pick_spec]

theorem integral_section (V : Vanish T) (y : H) : T.ch (split T V y) = y := by
  change T.ch (step T.b r _) = _
  rw [scale_image,pick_spec,T.rightInv]

theorem by_any (V : Vanish T) {y : H} {x : K} (h : T.ch x = T.divide y) :
    split T V y = step T.b r x :=
  independent T V ((pick_spec T V y).trans h.symm)

theorem at_multiple (V : Vanish T) (x : K) :
    split T V (N^r • T.ch x) = step T.b r x :=
  by_any T V (T.leftInv _).symm

end JetLift
