import KSFinalFourCoordinates

namespace KSFinal
noncomputable section
namespace Budget
open KSFull KSFinal.Actual KSFinal.Quartic Filter Topology

variable {d : ℚ}


variable {A : Type*} [CommRing A] [Algebra ℚ A]

namespace Readings
variable (r : Readings A)

def S (d : ℚ) := d • (r.coeff 0)^2 + (r.coeff 1)^2 + (r.coeff 2)^2
def T := (r.coeff 0)^2 + (r.coeff 1)^2 + (r.coeff 2)^2
def a (d h : ℚ) := 1 + h^2 • r.S d
def b (h : ℚ) (i : Fin 3) := (2*h) • r.coeff i
def c (h : ℚ) := 1 + h^4 • r.T
def e (h : ℚ) (i : Fin 3) := (2*h^2) • r.coeff i
def xcoef (d h : ℚ) : Fin 4 → A := Fin.cons (r.a d h) (r.b h)
def ycoef (h : ℚ) : Fin 4 → A := Fin.cons (r.c h) (r.e h)

def reading (d h : ℚ) (f : A →ₗ[ℚ] ℚ) : QMat :=
  ∑ i, ∑ j, f (r.xcoef d h i * r.ycoef h j) • col d i j

theorem reading_rotation (d h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    r.reading d h f ∈ rotations d := by
  apply Submodule.sum_mem
  intro i _
  apply Submodule.sum_mem
  intro j _
  exact (rotations d).smul_mem _ (in_rot _ _ (ia_ne_ib i j))

theorem by_parts (d h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    r.reading d h f =
      f (r.a d h*r.c h) • P d +
      (∑ i, f (r.b h i*r.c h) • leftAxis d i) +
      (∑ i, f (r.a d h*r.e h i) • rightAxis d i) +
      ∑ i, ∑ j, f (r.b h i*r.e h j) • (U d i * V d j) := by
  rw [reading,Fin.sum_univ_succ]
  have hh (i) : (∑ j, f (r.xcoef d h i * r.ycoef h j) • col d i j) =
      f (r.xcoef d h i * r.c h) • col d i 0 +
      ∑ j, f (r.xcoef d h i * r.e h j) • col d i j.succ :=
    Fin.sum_univ_succ _
  simp only [hh,Finset.sum_add_distrib]
  simp only [xcoef,Fin.cons_zero,Fin.cons_succ,
    col,ia,ib,posA,posB,U,V,Quartic.P,leftAxis,rightAxis]
  abel

def tail (d : ℚ) (f : A →ₗ[ℚ] ℚ) (h : ℚ) :=
  (h * f r.T + h^3 * f (r.S d * r.T)) • P d +
  (2*h^2) • (∑ i, f (r.coeff i * r.T) • leftAxis d i) +
  (2*h) • (∑ i, f (r.S d * r.coeff i) • rightAxis d i) +
  (4:ℚ) • ∑ i, ∑ j, f (r.coeff i * r.coeff j) • (U d i * V d j)

theorem continuous_tail (d : ℚ) (f : A →ₗ[ℚ] ℚ) : Continuous (r.tail d f) := by
  unfold tail
  fun_prop

theorem ac (d h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (r.a d h * r.c h) =
    f 1 + h^2*f (r.S d) + h^4*f r.T + h^6*f (r.S d*r.T) := by
  simp only [a,c,add_mul,mul_add,one_mul,mul_one,smul_mul_assoc,mul_smul_comm,
     map_add,map_smul,smul_eq_mul]
  ring

theorem bc (i : Fin 3) (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (r.b h i * r.c h) = (2*h)*f (r.coeff i) + (2*h^5)*f (r.coeff i*r.T) := by
  simp only [b,c,mul_add,mul_one,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem ae (i : Fin 3) (d h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (r.a d h * r.e h i) = (2*h^2)*f (r.coeff i) + (2*h^4)*f (r.S d*r.coeff i) := by
  simp only [a,e,add_mul,one_mul,smul_mul_assoc,mul_smul_comm,map_add,map_smul,smul_eq_mul]
  ring

theorem be (i j : Fin 3) (h : ℚ) (f : A →ₗ[ℚ] ℚ) :
    f (r.b h i * r.e h j) = (4*h^3)*f (r.coeff i*r.coeff j) := by
  simp only [b,e,smul_mul_assoc,mul_smul_comm,map_smul,smul_eq_mul]
  ring

end Readings

end Budget
end
end KSFinal
