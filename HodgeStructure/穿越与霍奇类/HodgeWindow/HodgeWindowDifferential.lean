import HodgeWindowLower

namespace HodgeWindow

variable {A : Type*} [AddCommGroup A] {P : Frame A}

/-- Projection data express that we work on the direct sum of the graded terms. -/
structure First (P : Frame A) where
  d : A →+ A
  square : ∀ x, d (d x) = 0
  grade : ∀ {i : ℤ} {x : A}, x ∈ P.wt i → d x ∈ P.wt i
  link : ∀ x, d (P.L x) = P.L (d x)
  part : ℤ → A → A
  lands : ∀ i x, part i x ∈ P.wt i
  stay : ∀ {i x}, x ∈ P.wt i → part i x = x
  project : ∀ i x, d (part i x) = part i (d x)

variable (D : First P)

abbrev ambient := A ⧸ D.d.range

def proj : A →+ ambient D := QuotientAddGroup.mk' D.d.range

def nextL : ambient D →+ ambient D :=
  QuotientAddGroup.map D.d.range D.d.range P.L (by
    rintro _ ⟨x,rfl⟩
    exact ⟨P.L x, D.link x⟩)

/-- Only the images of homogeneous cycles are weights in the quotient. -/
def column (i : ℤ) : AddSubgroup (ambient D) := (P.wt i ⊓ D.d.ker).map (proj D)

theorem on_class (x : A) : nextL D (proj D x) = proj D (P.L x) := rfl

theorem represents {i : ℤ} {x : ambient D} :
    x ∈ column D i ↔ ∃ y : A, (y ∈ P.wt i ∧ D.d y = 0) ∧ proj D y = x :=
  Iff.rfl

end HodgeWindow
