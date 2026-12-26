module

public import RankCompetition.NR01.TransferScaleAnchors

/-! A matrix over the coefficient field supplies the bilinear
form and the linear equations preserving the zero pattern of
the left and right factors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Real Matrix Filter Topology
open scoped Classical Matrix

namespace RankCompetition.NR01.Transfer.Scale

variable {n d : ℕ}

abbrev Square (d : ℕ) := Matrix (Fin d) (Fin d) ℝ

def bilinear (M : Square d) (x y : Profile d) := ∑ i, ∑ j, x i*M i j*y j

def matrixForm (M : Square d) : Profile d →ₗ[ℝ] Profile d →ₗ[ℝ] ℝ where
  toFun x :=
    { toFun := bilinear M x
      map_add' := fun a b => by simp [bilinear,mul_add,Finset.sum_add_distrib]
      map_smul' := fun a b => by
        simp only [bilinear,Pi.smul_apply,smul_eq_mul,RingHom.id_apply,Finset.mul_sum]
        exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring }
  map_add' x y := by
    apply LinearMap.ext
    intro z
    change bilinear M (x+y) z = bilinear M x z + bilinear M y z
    simp [bilinear,add_mul,Finset.sum_add_distrib]
  map_smul' a x := by
    apply LinearMap.ext
    intro z
    change bilinear M (a • x) z = a*bilinear M x z
    simp only [bilinear,Pi.smul_apply,smul_eq_mul,Finset.mul_sum]
    exact Finset.sum_congr rfl fun _ _ => Finset.sum_congr rfl fun _ _ => by ring

def formOf (M : Square d) (h : ∀ i j, RationalAt n (M i j)) : Pairing n d where
  form := matrixForm M
  known x y hx hy := by
    change Defined n 1 (∑ i, ∑ j, x i*M i j*y j)
    exact Defined.total fun i _ => Defined.total fun j _ => ((hx i).mul (h i j)).mul (hy j)
  continuous := by
    change Continuous (fun p : Profile d × Profile d => bilinear M p.1 p.2)
    unfold bilinear
    fun_prop

abbrev unitAt (i : Fin d) : Profile d := Pi.single i 1

lemma bilinear_apply (M : Square d) (x y : Profile d) :
    bilinear M x y = ∑ j, (∑ i, x i*M i j)*y j := by
  rw [bilinear,Finset.sum_comm]
  exact Finset.sum_congr rfl fun _ _ => (Finset.sum_mul ..).symm

lemma bilinear_unit_left (M : Square d) (i : Fin d) (y : Profile d) :
    bilinear M (unitAt i) y = ∑ j, M i j*y j := by
  simp [bilinear_apply,unitAt,Pi.single_apply]

lemma bilinear_unit_right (M : Square d) (x : Profile d) (j : Fin d) :
    bilinear M x (unitAt j) = ∑ i, x i*M i j := by
  simp [bilinear,unitAt,Pi.single_apply]

namespace Pairing

variable (B : Pairing n d)

def pinned (x : Profile d) : Flat d where
  carrier := {y | ∀ i : Fin d, B.form x (unitAt i) = 0 → B.form y (unitAt i) = 0}
  zero_mem' := by simp
  add_mem' := by
    intro a b ha hb i hi
    rw [map_add,LinearMap.add_apply,ha i hi,hb i hi,zero_add]
  smul_mem' := by
    intro a b hb i hi
    rw [map_smul,LinearMap.smul_apply,hb i hi,smul_zero]

lemma pin_good (hn : 0 < n) (x : Profile d) : Good n (B.pinned x) := by
  apply (Good.full n d).restrict hn le_top
  intro y _ hh
  have he : ¬∀ i, B.form x (unitAt i) = 0 → B.form y (unitAt i) = 0 := hh
  push Not at he
  obtain ⟨i,hi,hne⟩ := he
  exact ⟨B.form.flip (unitAt i),fun _ hy => B.known _ _ hy (over_unit _ _),
    fun _ ha => LinearMap.mem_ker.mpr (ha i hi),hne⟩

lemma pin_self (x : Profile d) : x ∈ B.pinned x := fun _ hi => hi

end Pairing
end RankCompetition.NR01.Transfer.Scale
