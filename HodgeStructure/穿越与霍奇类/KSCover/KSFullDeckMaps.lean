import KSFullDeckKernel

namespace KSDeck
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

variable {A : Type} [AddCommGroup A] [Module ℂ A]
variable {B : Type} [AddCommGroup B] [Module ℂ B]

/-- Weakly entire maps. All target spaces used later are finite dimensional. -/
def reg (F : V → A) := ∀ φ : A →ₗ[ℂ] ℂ, nice (fun x => φ (F x))

theorem const (a : A) : reg (fun _ => a) := fun _ => nice.fromHol contDiff_const

theorem addReg {F G : V → A} (u : reg F) (v : reg G) : reg (F+G) := by
  intro φ
  simp only [Pi.add_apply,map_add]
  exact (u φ).add (v φ)

theorem scale {F : V → A} {f : V → ℂ} (h : nice f) (u : reg F) :
    reg (fun x => f x • F x) := by
  intro φ
  simp only [map_smul,smul_eq_mul]
  exact h.mul (u φ)

theorem post {F : V → A} (h : reg F) (f : A →ₗ[ℂ] B) :
    reg (fun x => f (F x)) :=
  fun φ => h (φ.comp f)

theorem pre {F : V → A} (h : reg F) {g : V → V} (e : ContDiff ℂ ω g) :
    reg (fun x => F (g x)) :=
  fun φ => (h φ).comp e

theorem sumReg {J : Type} [Fintype J] (F : J → V → A) (h : ∀ i, reg (F i)) :
    reg (fun x => ∑ i, F i x) := by
  intro φ
  simp only [map_sum]
  exact nice.sum (fun i x => φ (F i x)) (fun i => h i φ)

theorem scalarReg {f : V → ℂ} (h : nice f) : reg f := by
  simpa only [smul_eq_mul,mul_one] using scale h (const (1:ℂ))

theorem regScalar {f : V → ℂ} (h : reg f) : nice f := h LinearMap.id

variable [FiniteDimensional ℂ A]

theorem variableApply (L : V → A →ₗ[ℂ] B) (h : ∀ a, reg (fun x => L x a))
    {F : V → A} (t : reg F) : reg (fun x => L x (F x)) := by
  let b := Module.finBasis ℂ A
  have e : (fun x => L x (F x)) = (fun x => ∑ i, b.coord i (F x) • L x (b i)) := by
    funext x
    simp_rw [←map_smul,←map_sum,Module.Basis.coord_apply,Module.Basis.sum_repr]
  rw [e]
  exact sumReg (fun i x => b.coord i (F x) • L x (b i)) (fun i => scale (t _) (h _))

theorem operator (L : V → A →ₗ[ℂ] B) (h : ∀ a, reg (fun x => L x a)) : reg L := by
  let b := Module.finBasis ℂ A
  have e : L = fun x => ∑ i, (b.coord i).smulRight (L x (b i)) := by
    funext x
    apply LinearMap.ext
    intro a
    simp_rw [LinearMap.sum_apply,LinearMap.smulRight_apply,←map_smul,←map_sum,
       Module.Basis.coord_apply,Module.Basis.sum_repr]
  rw [e]
  exact sumReg (fun i x => (b.coord i).smulRight (L x (b i)))
    (fun i => post (h (b i)) (LinearMap.smulRightₗ (b.coord i)))

end
end KSDeck