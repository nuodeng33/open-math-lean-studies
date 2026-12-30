namespace PairedSections

variable {R : Type} [Lean.Grind.IntModule R] {ι : Type}

def clean (d : ι → ι → R) (p : ι → R) (u : R) (i j : ι) : R :=
    d i j - p i - p j + u

theorem normalize (d : ι → ι → R) (p : ι → R) (u : R)
    (i j : ι) (zero : d i j = 0) (x y : ι) :
    clean d p u x y - (u-p x) - (u-p y) -
      (clean d p u i j - (u-p i) - (u-p j)) = d x y := by
  unfold clean
  grind

theorem independent (s : R) (a : ι → R) (i j : ι)
    (star : ∀ x, s+a x=0) (edge : s+a i+a j=0) :
    s=0 ∧ ∀ x, a x = 0 := by
  have A := star i
  have B := star j
  have z : s=0 := by grind
  refine ⟨z,?_⟩
  intro x
  have h := star x
  grind

theorem gauge_basis (d : ι → ι → R) (p : ι → R) (u : R)
    (i j : ι) (zero : d i j = 0) (inf : ∀ x, u-p x = 0)
    (base : clean d p u i j = 0) (other : ∀ x y, clean d p u x y=0) :
    u=0 ∧ (∀ x, p x = 0) ∧ ∀ x y, d x y = 0 := by
  have h := independent u (fun x => -p x) i j (by intro x; have := inf x; grind)
    (by unfold clean at base; grind)
  obtain ⟨U,P⟩ := h
  refine ⟨U,?_,?_⟩
  · intro x
    have w := P x
    grind
  · intro x y
    have w := normalize d p u i j zero x y
    rw [other,inf,inf,base,inf,inf] at w
    grind

end PairedSections
