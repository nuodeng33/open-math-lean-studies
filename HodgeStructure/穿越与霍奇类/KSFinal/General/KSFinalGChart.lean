import KSFinalGCoordinates

namespace KSFinal
noncomputable section
namespace Standard
open Filter Topology
variable {m r : ℕ}

variable {A : Type*} [CommRing A] [Algebra ℚ A]
namespace Chart
variable (t : Chart m A) (s : Shape m r)


def S := ∑ i, s.p i • (t.coeff i)^2
def T := ∑ j, s.q j • (t.coeff (s.buddy j))^2
def alpha (h : ℚ) := 1 + h^2 • t.S s
def beta (h : ℚ) := 1 + h^4 • t.T s
def xi (h : ℚ) (i : Fin m) := (2*h) • t.coeff i
def eta (h : ℚ) (j : Fin r) := (2*h^2) • t.coeff (s.buddy j)
def xc (h : ℚ) : Option (Fin m) → A := fun i => Option.elim i (t.alpha s h) (t.xi h)
def yc (h : ℚ) : Option (Fin r) → A := fun i => Option.elim i (t.beta s h) (t.eta s h)

def reading (h : ℚ) (f : A →ₗ[ℚ] ℚ) : Mat m r ℚ :=
  ∑ i, ∑ j, f (t.xc s h i * t.yc s h j) • s.rot (ia i) (ib j)

theorem reading_rotation (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    t.reading s h f ∈ s.rotations := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact s.rotations.smul_mem _ (s.in_rot _ _)

theorem by_parts (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    t.reading s h f =
      f (t.alpha s h*t.beta s h) • s.P +
      (∑ i, f (t.xi h i*t.beta s h) • s.X i) +
      (∑ j, f (t.alpha s h*t.eta s h j) • s.Y j) +
      ∑ i, ∑ j, f (t.xi h i*t.eta s h j) • s.Z i j := by
  simp only [reading,Fintype.sum_option,Finset.sum_add_distrib]
  simp only [xc,yc,Option.elim_none,Option.elim_some,ia,ib,Shape.P,Shape.X,Shape.Y,Shape.Z]
  abel

def tail (f : A →ₗ[ℚ] ℚ) (h : ℚ) :=
  (h * f (t.T s) + h^3 * f (t.S s * t.T s)) • s.P +
  (2*h^2) • (∑ i, f (t.coeff i * t.T s) • s.X i) +
  (2*h) • (∑ j, f (t.S s * t.coeff (s.buddy j)) • s.Y j) +
  (4:ℚ) • ∑ i, ∑ j, f (t.coeff i * t.coeff (s.buddy j)) • s.Z i j

theorem continuous_tail (f : A →ₗ[ℚ] ℚ) : Continuous (t.tail s f) := by
  unfold tail
  fun_prop

theorem ac (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (t.alpha s h * t.beta s h) =
    f 1 + h^2*f (t.S s) + h^4*f (t.T s) + h^6*f (t.S s*t.T s) := by
  simp only [alpha,beta,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
     map_add,map_smul,smul_eq_mul]
  ring

theorem bc (i : Fin m) (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (t.xi h i * t.beta s h) = (2*h)*f (t.coeff i) + (2*h^5)*f (t.coeff i*t.T s) := by
  simp only [xi,beta,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem ae (j : Fin r) (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (t.alpha s h * t.eta s h j) =
    (2*h^2)*f (t.coeff (s.buddy j)) + (2*h^4)*f (t.S s*t.coeff (s.buddy j)) := by
  simp only [alpha,eta,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem be (i : Fin m) (j : Fin r) (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (t.xi h i * t.eta s h j) = (4*h^3)*f (t.coeff i*t.coeff (s.buddy j)) := by
  simp only [xi,eta,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  ring

theorem expansion (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    t.reading s h f =
      f 1 • s.P + (2*h) • (∑ i, f (t.coeff i) • s.X i) +
      h^2 • (f (t.S s) • s.P + (2:ℚ) • ∑ j, f (t.coeff (s.buddy j)) • s.Y j) +
      h^3 • t.tail s f h := by
  rw [by_parts,tail]
  simp only [ac,bc,ae,be,add_smul,mul_smul,Finset.sum_add_distrib,← Finset.smul_sum]
  module

end Chart

end Standard
end
end KSFinal
