import KSFullObservable
import KSFullCoreSpin

namespace KSClifford
open Finset KSClifford.System
open scoped Matrix

variable {K N I : Type*} [Field K] [Fintype N]

def read₂ (P : Mat K N) (u v : N → K) := u ⬝ᵥ (P *ᵥ v)

def read₄ (q : Tensor K N) (u v w x : N → K) :=
  ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * x l * q i j k l

theorem read₂_weight {g : Mat K N} {u v : N → K} {a b : K}
    (hu : gᵀ *ᵥ u = a • u) (hv : gᵀ *ᵥ v = b • v) (P : Mat K N) :
    read₂ (D₂ g P) u v = (a+b) * read₂ P u v := by
  rw [read₂,D₂,Matrix.add_mulVec,dotProduct_add,← Matrix.mulVec_mulVec,
     ← Matrix.mulVec_mulVec,Matrix.dotProduct_mulVec u g,
     ← Matrix.mulVec_transpose,hu,hv,Matrix.mulVec_smul,smul_dotProduct,dotProduct_smul,
     smul_eq_mul,smul_eq_mul,add_mul,read₂]

theorem read₂_invariant {g A : Mat K N} (hA : D₂ g A = 0) {u v : N → K} {a b : K}
    (hu : gᵀ *ᵥ u = a • u) (hv : gᵀ *ᵥ v = b • v) (hab : a+b ≠ 0) :
    read₂ A u v = 0 := by
  have e := read₂_weight hu hv A
  rw [hA] at e
  have h : read₂ (0:Mat K N) u v = 0 := by simp [read₂]
  exact (mul_eq_zero.mp (e.symm.trans h)).resolve_left hab

theorem read₂_prod (P Q : Mat K N) (u v w x : N → K) :
    read₂ P u v * read₂ Q w x =
      ∑ i, ∑ j, ∑ k, ∑ l, u i * v j * w k * x l * (P i j * Q k l) := by
  have e (P : Mat K N) (u v : N → K) : read₂ P u v = ∑ i, ∑ j, u i * (P i j * v j) := by
    simp only [read₂,Matrix.mulVec,dotProduct,mul_sum]
  simp only [e,sum_mul]
  simp only [mul_sum]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

theorem read₄_square (P : Mat K N) (u v w x : N → K) :
    read₄ (sq4 P) u v w x =
       read₂ P u v * read₂ P w x - read₂ P u w * read₂ P v x +
       read₂ P u x * read₂ P v w := by
  simp only [read₄,sq4,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib,read₂_prod]
  apply congrArg₂ (· + ·)
  · apply congrArg₂ (· - ·)
    · rfl
    refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring
  · refine sum_congr rfl fun i _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    conv_rhs => rw [sum_comm]
    refine sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
    ring

theorem read₄_linear (q r : Tensor K N) (a b : K) (u v w x : N → K) :
    read₄ (fun i j k l => a*q i j k l + b*r i j k l) u v w x =
      a * read₄ q u v w x + b * read₄ r u v w x := by
  simp only [read₄,mul_sum,← sum_add_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ =>
      sum_congr rfl fun k _ => sum_congr rfl fun l _ => ?_
  ring

variable [Fintype I]

theorem read₄_sum (r : I → Tensor K N) (s : I → K) (u v w x : N → K) :
    read₄ (fun i j k l => ∑ t, s t * r t i j k l) u v w x =
      ∑ t, s t * read₄ (r t) u v w x := by
  simp only [read₄,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun k _ => ?_
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun l _ => sum_congr rfl fun t _ => ?_
  ring

end KSClifford
