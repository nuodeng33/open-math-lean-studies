import DriftMain
import Mathlib.LinearAlgebra.Matrix.Charpoly.Coeff
import Mathlib.LinearAlgebra.Matrix.Adjugate
noncomputable section
namespace MovingPole
open Polynomial Finset Matrix
variable {A B : Type*} [CommRing A] [CommRing B]
variable {φ : A →+* B} {p q : A} {z : B} {f : A[X]}
variable {ι : Type*} [Fintype ι] [DecidableEq ι]

theorem monicRelation (hi : Function.Injective φ) (he : φ p = φ q * z)
    (hf : f.Monic) (hz : f.eval₂ φ z = 0) : Relation f.natDegree p q := by
  refine ⟨fun i => -f.coeff i,hi ?_⟩
  rw [eval₂_eq_sum_range,sum_range_succ,hf.coeff_natDegree,map_one,one_mul] at hz
  have hh : z^f.natDegree =
      -∑ i ∈ range f.natDegree, φ (f.coeff i) * z^i := eq_neg_of_add_eq_zero_left
        ((add_comm _ _).trans hz)
  rw [_root_.map_pow,he,mul_pow,hh,mul_neg,Finset.mul_sum,← sum_neg_distrib,map_sum]
  refine sum_congr rfl ?_
  intro i hi'
  simp only [map_mul,map_neg,_root_.map_pow,he,mul_pow]
  have ee : φ q ^ f.natDegree = (φ q)^i * (φ q)^(f.natDegree-i) := by
    rw [←pow_add,Nat.add_sub_of_le (le_of_lt (mem_range.mp hi'))]
  rw [ee]
  ring

theorem eigenRelation [Nontrivial A] (hi : Function.Injective φ) (he : φ p = φ q * z)
    {M : Matrix ι ι A} {v : ι → B} {i : ι}
    (hv : M.map φ *ᵥ v = z • v) (hi' : v i ∈ nonZeroDivisors B) :
    Relation (Fintype.card ι) p q := by
  rw [← M.charpoly_natDegree_eq_dim]
  apply monicRelation hi he M.charpoly_monic
  rw [←eval_map,← Matrix.charpoly_map,Matrix.eval_charpoly]
  apply Matrix.det_eq_zero_of_mulVec_eq_zero_of_mem_nonZeroDivisors _ hi'
  rw [sub_mulVec, hv]
  have h : scalar ι z = z • (1 : Matrix ι ι B) := by
    ext a b
    by_cases hg : a = b <;> simp [scalar_apply,hg]
  rw [h,smul_mulVec, one_mulVec,sub_self]

end MovingPole
