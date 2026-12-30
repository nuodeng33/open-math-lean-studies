/-! Affine correction, independent conjugation and transport of coefficients. -/
namespace TwistFiltration
variable {R : Type} [Lean.Grind.CommRing R]

theorem affine_correction (m n x y : R) (hinv : m*n=1) (hy : y=0) :
    (m*n,x+m*y)=(1,x) := by grind

theorem two_step_power (u : R) :
    (1+4*u)^2=1+8*(u+2*u^2) := by grind

theorem independent_conjugation (x y : Int) (h : x+y=0) (g : -x+y=0) :
    x=0 ∧ y=0 := by omega

theorem separate_summands {I : Type} (x y : I → Int)
    (h : ∀ i, x i+y i=0) (g : ∀ i, -x i+y i=0) :
    (∀ i, x i=0) ∧ (∀ i, y i=0) := by
  constructor
  · exact fun i => (independent_conjugation (x i) (y i) (h i) (g i)).1
  · exact fun i => (independent_conjugation (x i) (y i) (h i) (g i)).2

theorem transport_coefficients {I U W : Type} (f : (I → U) → W) (test : I → W → U)
    (old : U → Prop) (new : W → Prop) (h : ∀ i x, test i (f x)=x i)
    (hback : ∀ i z, new z → old (test i z))
    (hfwd : ∀ x, (∀ i, old (x i)) → new (f x))
    (x : I → U) : new (f x) ↔ ∀ i, old (x i) := by
  constructor
  · intro hq i
    rw [← h i x]
    exact hback i _ hq
  · exact hfwd x
end TwistFiltration
