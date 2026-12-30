namespace MarkedTwist

variable {R : Type} [Lean.Grind.IntModule R]

def signedEq (u v : R) : Prop := u=v ∨ u= -v

def upToHalf (a b c d x y z t : R) : Prop :=
  ∃ s:R, s+s=0 ∧ a=x+s ∧ b=y+s ∧ c=z+s ∧ d=t+s

theorem four_equal (a b c d x y z t : R)
    (u : a+b+c+d=0) (v : x+y+z+t=0)
    (p : a+b=x+y) (q : a+c=x+z) (r : a+d=x+t) :
    upToHalf a b c d x y z t := by
  refine ⟨a-x,?_⟩
  grind

def relabel (a b c d x y z t : R) : Prop :=
    upToHalf a b c d x y z t ∨ upToHalf a b c d y x t z ∨
    upToHalf a b c d z t x y ∨ upToHalf a b c d t z y x

theorem four_signs (a b c d x y z t : R)
    (u : a+b+c+d=0) (v : x+y+z+t=0)
    (p : signedEq (a+b) (x+y)) (q : signedEq (a+c) (x+z)) (r : signedEq (a+d) (x+t)) :
    relabel a b c d x y z t ∨ relabel a b c d (-x) (-y) (-z) (-t) := by
  unfold relabel
  obtain p|p := p <;> obtain q|q := q <;> obtain r|r := r
  · left
    left
    apply four_equal <;> grind
  · right
    right
    right
    right
    apply four_equal <;> grind
  · right
    right
    right
    left
    apply four_equal <;> grind
  · left
    right
    left
    apply four_equal <;> grind
  · right
    right
    left
    apply four_equal <;> grind
  · left
    right
    right
    left
    apply four_equal <;> grind
  · left
    right
    right
    right
    apply four_equal <;> grind
  · right
    left
    apply four_equal <;> grind

theorem all_edges {ι : Type} (a b c : ι) (ab : a ≠ b) (ac : a ≠ c) (bc : b ≠ c)
    (u v : ι → R) (pairs : ∀ i j, i ≠ j → u i + u j = v i + v j) :
    ∃ s : R, s+s=0 ∧ ∀ i, u i = v i + s := by
  have l := pairs a b ab
  have m := pairs a c ac
  have n := pairs b c bc
  have hh : u a-v a+(u a-v a) = 0 := by grind
  refine ⟨u a-v a,hh,?_⟩
  intro i
  by_cases h : i = a
  · subst i
    grind
  have z := pairs i a h
  calc
    _ = u i + (u a-v a+(u a-v a)) := by rw [hh]; grind
    _ = (u i + u a) -v a +(u a-v a) := by grind
    _ = v i + (u a-v a) := by rw [z]; grind

end MarkedTwist
