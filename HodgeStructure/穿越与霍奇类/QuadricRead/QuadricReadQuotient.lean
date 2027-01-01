import QuadricReadColumn

noncomputable section

open TensorProduct

namespace QuadricRead

variable {k U V T A B : Type*} [Field k]
    [AddCommGroup U] [AddCommGroup V] [AddCommGroup T] [AddCommGroup A] [AddCommGroup B]
    [Module k U] [Module k V] [Module k T] [Module k A] [Module k B]

variable {Y Z W H : Type*} [AddCommGroup Y] [AddCommGroup Z] [AddCommGroup W]
    [AddCommGroup H] [Module k Y] [Module k Z] [Module k W] [Module k H]

variable {D : U →ₗ[k] V} {δ : A →ₗ[k] T} {ρ : B →ₗ[k] T}
    {d₀ : Y →ₗ[k] Z} {d₁ : Z →ₗ[k] W} {R : B →ₗ[k] H}
    (c : Corner D δ ρ d₀ d₁ R)


def edgeSection {t : B} (ht : R t = 0) :
    V ⧸ D.range →ₗ[k] Z ⧸ d₀.range :=
  D.range.liftQ
    (d₀.range.mkQ.comp (c.incl.comp ((TensorProduct.mk k V T).flip (ρ t)))) (by
      rintro _ ⟨u,rfl⟩
      change (Submodule.Quotient.mk (c.incl (D u ⊗ₜ[k] ρ t)) : Z ⧸ d₀.range) = 0
      exact (Submodule.Quotient.mk_eq_zero _).mpr ⟨_,top_exact c ht u⟩)

def edgeRead (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0) :
    Z ⧸ d₀.range →ₗ[k] V ⧸ D.range :=
  d₀.range.liftQ (D.range.mkQ.comp ((coeff l V).comp c.proj)) (by
    rintro _ ⟨y,rfl⟩
    exact (Submodule.Quotient.mk_eq_zero _).mpr (top_boundary c l h y))

theorem read_section (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0)
    {t : B} (ht : R t = 0) (hone : l (ρ t) = 1) (x : V ⧸ D.range) :
    edgeRead c l h (edgeSection c ht x) = x := by
  obtain ⟨w,rfl⟩ := D.range.mkQ_surjective x
  change D.range.mkQ (coeff l V (c.proj (c.incl (w ⊗ₜ[k] ρ t)))) = D.range.mkQ w
  rw [c.retract,coeff_pure,hone,one_smul]

def outQ (c : Corner D δ ρ d₀ d₁ R) : Z ⧸ d₀.range →ₗ[k] W :=
  d₀.range.liftQ d₁ (by rintro _ ⟨y,rfl⟩; exact c.square y)

theorem section_closed {t : B} (ht : R t = 0) (x : V ⧸ D.range) :
    outQ c (edgeSection c ht x) = 0 := by
  obtain ⟨w,rfl⟩ := D.range.mkQ_surjective x
  exact top_closed c ht w

def classSection {t : B} (ht : R t = 0) :
    V ⧸ D.range →ₗ[k] (outQ c).ker :=
  (edgeSection c ht).codRestrict _ (section_closed c ht)

def classRead (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0) :
    (outQ c).ker →ₗ[k] V ⧸ D.range :=
  (edgeRead c l h).comp (outQ c).ker.subtype

theorem split_cohomology (l : T →ₗ[k] k) (h : ∀ x, l (δ x) = 0)
    {t : B} (ht : R t = 0) (hone : l (ρ t) = 1) :
    Function.LeftInverse (classRead c l h) (classSection c ht) :=
  read_section c l h ht hone

end QuadricRead
