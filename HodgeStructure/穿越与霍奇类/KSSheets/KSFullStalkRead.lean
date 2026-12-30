import KSFullStalkScalar

namespace KSStalk
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSPlane (Lift sector reset grid)
open KSDeck (V Γ Sec)
variable {A : Type} [AddCommGroup A] [Module ℂ A] [FiniteDimensional ℂ A]
  {U : KSDeck.System A} (T : Lift U)

variable (p : V)

def supports (v : R Γ) := ∃ y : Both (R Γ),
  product (f p) (g p) y = bottom (bottom v)

theorem criterion (v : R Γ) : supports p v ↔ KSActive.vanishes both p v := by
  have h : product (f p) (g p) (bottom (bottom v))=0 := by
    funext i j
    fin_cases i <;> fin_cases j <;> simp [bottom,product,D]
  exact (KSActive.pairedExact p).1 _ h

theorem measured {u : V → Γ → ℂ} (h : uniform u) :
    supports p (mk h) ↔ ∀ᶠ x in 𝓝 0, ∀ j ∈ both (x+p), u x j=0 := by
  rw [criterion,KSActive.vanishesIff]

def equal (x y : (grid A).Total) :=
  ∀ φ, supports p (top T p φ x - top T p φ y)

def nonzero (x : (grid A).Total) :=
  ∃ φ, ¬supports p (top T p φ x)

theorem agrees {F H : V → A} {x y : (grid A).Total}
    (u : T.actual F x) (v : T.actual H y) (q : KSDeck.Data.along F H) :
    equal T p x y := by
  intro φ
  apply (measured p ((regular p φ (sectionAt T x)).sub
    (regular p φ (sectionAt T y)))).mpr
  apply Eventually.of_forall
  intro z j r
  change φ ((sectionAt T x j).val (z+p)) - φ ((sectionAt T y j).val (z+p)) = 0
  rw [topAt T _ x u j r,topAt T _ y v j r,q _ ((isJoint _ _).mp r),sub_self]

theorem away {x : (grid A).Total} (h : ¬(both p).Nonempty) : ¬nonzero T p x := by
  rintro ⟨φ,q⟩
  apply q
  apply KSActive.far p h
  funext i j
  fin_cases i <;> fin_cases j <;> simp [bottom,product,D]

end
end KSStalk