import TriangleExact
import Mathlib.Analysis.InnerProductSpace.Spectrum

noncomputable section

namespace TriangleReturn

open Finset
open scoped RealInnerProductSpace

variable {E I J : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [Fintype I] [Fintype J]

abbrev Tri (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] E →ₗ[ℝ] ℝ

abbrev Plane (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] :=
  E →ₗ[ℝ] E →ₗ[ℝ] ℝ

structure Symmetric (t : Tri E) : Prop where
  front : ∀ x y z, t x y z = t y x z
  back : ∀ x y z, t x y z = t x z y

def coords (t : Tri E) (b : OrthonormalBasis I ℝ E) : Cube I :=
  fun i j k => t (b i) (b j) (b k)

theorem linExpansion (f : E →ₗ[ℝ] ℝ) (b : OrthonormalBasis I ℝ E) (x : E) :
    ∑ i, ⟪b i,x⟫*f (b i) = f x := by
  have h := congrArg f (b.sum_repr x)
  simpa only [OrthonormalBasis.repr_apply_apply,map_sum,map_smul,smul_eq_mul] using h

theorem linPair (f g : E →ₗ[ℝ] ℝ) (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ E) :
    ∑ i, f (b i)*g (b i) = ∑ j, f (c j)*g (c j) := by
  calc
    _ = ∑ i, ∑ j, f (c j)*(⟪b i,c j⟫*g (b i)) := by
      refine sum_congr rfl fun i _ => ?_
      nth_rw 1 [← linExpansion f c (b i)]
      rw [sum_mul]
      refine sum_congr rfl fun j _ => ?_
      rw [real_inner_comm]
      ring
    _ = _ := by
      rw [sum_comm]
      simp_rw [←mul_sum,linExpansion]

def bilPair (f g : Plane E) (b : OrthonormalBasis I ℝ E) :=
  ∑ i, ∑ j, f (b i) (b j)*g (b i) (b j)

theorem bilEqual (f g : Plane E) (b : OrthonormalBasis I ℝ E)
    (c : OrthonormalBasis J ℝ E) : bilPair f g b = bilPair f g c := by
  unfold bilPair
  simp_rw [fun i => linPair (f (b i)) (g (b i)) b c]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  simpa only [LinearMap.flip_apply] using linPair (f.flip (c j)) (g.flip (c j)) b c

def sliceGram (t : Tri E) (b : OrthonormalBasis I ℝ E) : Plane E :=
  LinearMap.mk₂ ℝ (fun x y => bilPair (t x) (t y) b)
    (by intros; simp only [map_add,bilPair,LinearMap.add_apply,add_mul,sum_add_distrib])
    (by intros; simp only [map_smul,bilPair,LinearMap.smul_apply,smul_eq_mul,mul_assoc,mul_sum])
    (by intros; simp only [map_add,bilPair,LinearMap.add_apply,mul_add,sum_add_distrib])
    (by intros; simp only [map_smul,bilPair,LinearMap.smul_apply,smul_eq_mul,mul_sum]
        exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring)

theorem sliceEqual (t : Tri E) (b : OrthonormalBasis I ℝ E) (c : OrthonormalBasis J ℝ E) :
    sliceGram t b = sliceGram t c := by
  ext x y
  exact bilEqual (t x) (t y) b c

end TriangleReturn
