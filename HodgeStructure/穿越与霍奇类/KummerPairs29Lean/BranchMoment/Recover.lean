import BranchMoment.Moment

namespace BranchMoment
variable {R : Type} [Lean.Grind.Field R]

def sameLabels (a b c d A B C D : R) : Prop :=
  (a=A ∧ b=B ∧ c=C ∧ d=D) ∨
  (a=B ∧ b=A ∧ c=D ∧ d=C) ∨
  (a=C ∧ b=D ∧ c=A ∧ d=B) ∨
  (a=D ∧ b=C ∧ c=B ∧ d=A)

theorem sign_pair (s t : R) (h : s^2=t^2) : s=t ∨ s = -t := by
  grind

theorem recover (a b c d A B C D : R) (two : (2 : R) ≠ 0)
    (h : a+b+c+d = 0) (H : A+B+C+D = 0)
    (same : ∀ x y : R, form a b c x y = form A B C x y) :
    sameLabels a b c d A B C D ∨ sameLabels a b c d (-A) (-B) (-C) (-D) := by
  have s := same 1 0
  have t := same 0 1
  have u := same 1 1
  rw [axis_x,axis_x] at s
  rw [axis_y,axis_y] at t
  rw [axis_sum,axis_sum] at u
  have s1 := sign_pair _ _ s
  have t1 := sign_pair _ _ t
  have u1 := sign_pair _ _ u
  unfold sameLabels
  clear s t u same
  obtain ss | ss := s1 <;> obtain tt | tt := t1 <;> obtain uu | uu := u1
  · left
    left
    grind
  · right
    right
    left
    grind
  · right
    right
    right
    right
    grind
  · left
    right
    right
    left
    grind
  · right
    right
    right
    left
    grind
  · left
    right
    right
    right
    grind
  · left
    right
    left
    grind
  · right
    left
    grind

theorem radical (a b c d x y : R)
    (hd : d = -a-b-c) (hne : -16*a*b*c*d ≠ 0)
    (hzero : form a b c x y = 0)
    (hadd : ∀ u v, form a b c (x+u) (y+v) = form a b c u v) :
    x=0 ∧ y=0 := by
  have hx := hadd 1 0
  have hy := hadd 0 1
  clear hadd
  unfold form at *
  grind

theorem kernel (a b c d A B C : R)
    (hd : d = -a-b-c) (hne : -16*a*b*c*d ≠ 0)
    {G : Type} [Mul G] (x y p q : G → R)
    (addx : ∀ i j, x (i*j) = x i + x j) (addy : ∀ i j, y (i*j) = y i + y j)
    (addp : ∀ i j, p (i*j) = p i + p j) (addq : ∀ i j, q (i*j) = q i + q j)
    (surj : ∀ u v, ∃ i, x i = u ∧ y i = v)
    (same : ∀ i, form a b c (x i) (y i) = form A B C (p i) (q i))
    (i : G) (hp : p i = 0) (hq : q i = 0) :
    x i = 0 ∧ y i = 0 := by
  apply radical a b c d (x i) (y i) hd hne
  · rw [same, hp, hq]
    unfold form
    grind
  intro u v
  obtain ⟨j,rfl,rfl⟩ := surj u v
  rw [← addx, ← addy, same, same, addp, addq, hp, hq,
      Lean.Grind.AddCommMonoid.zero_add, Lean.Grind.AddCommMonoid.zero_add]

end BranchMoment
