import KSFullOuterDual

namespace KSOuter
open Finset KSSeed
open scoped Matrix
noncomputable section

abbrev Bits (I : Type*) := I → Fin 2
abbrev Tensor (I : Type*) := Matrix (Bits I) (Bits I) ℂ

variable {I : Type*} [Fintype I] [DecidableEq I]

def tensor (F : I → R2) : Tensor I := Matrix.of fun x y => ∏ i, F i (x i) (y i)

theorem tensorProd (F G : I → R2) :
    tensor (fun i => F i * G i) = tensor F * tensor G := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.mul_apply]
  rw [Fintype.prod_sum (κ:=fun _ : I => Fin 2) (fun i j => F i (x i) j*G i j (y i))]
  exact sum_congr rfl fun _ _ => prod_mul_distrib

omit [DecidableEq I] in
theorem tensorOne : tensor (fun _ : I => 1) = 1 := by
  ext x y
  simp only [tensor,Matrix.of_apply,Matrix.one_apply,Fintype.prod_boole,funext_iff]

omit [DecidableEq I] in
theorem transTensor (F : I → R2) : (tensor F)ᵀ = tensor (fun i => (F i)ᵀ) := rfl

def part (A : Tensor I) (i : I) (x y : Bits I) : R2 :=
  Matrix.of fun r s => A (Function.update x i r) (Function.update y i s)

theorem uniqueAt (F : I → R2) (i : I) (h : ∀ j, j ≠ i → F j = 1) (w y : Bits I) (s : Fin 2) :
    tensor F w (Function.update y i s) =
    ∑ t, if w = Function.update y i t then F i t s else 0 := by
  have k (t : Fin 2) : w = Function.update y i t → t = w i := by
    intro ht
    rw [ht,Function.update_self]
  rw [Finset.sum_eq_single (w i)]
  · split_ifs with e
    · have a : ∀ j ∈ univ, j ≠ i → F j (w j) (Function.update y i s j) = 1 := by
        intro j _ hj
        have q : w j = y j := by simpa only [Function.update_of_ne hj] using congrFun e j
        rw [h _ hj,q,Function.update_of_ne hj,Matrix.one_apply_eq]
      rw [tensor,Matrix.of_apply,Finset.prod_eq_single_of_mem i (mem_univ i) a,
          Function.update_self]
    have m : ∃ j, j ≠ i ∧ w j ≠ y j := by
      by_contra! q
      apply e
      funext j
      by_cases t : j=i
      · rw [t,Function.update_self]
      rw [Function.update_of_ne t,q j t]
    obtain ⟨j,hj,hv⟩ := m
    rw [tensor,Matrix.of_apply]
    apply prod_eq_zero (mem_univ j)
    rw [h j hj,Function.update_of_ne hj,Matrix.one_apply_ne hv]
  · intro t _ r
    exact ite_eq_right (fun e => r (k t e))
  intro r
  exact False.elim (r (mem_univ _))

theorem rightPart (F : I → R2) (i : I) (h : ∀ j, j ≠ i → F j = 1)
    (A : Tensor I) (x y : Bits I) :
    part (A*tensor F) i x y = part A i x y * F i := by
  ext u v
  simp only [part,Matrix.of_apply,Matrix.mul_apply,uniqueAt F i h,mul_sum,mul_ite,mul_zero]
  rw [sum_comm]
  simp

theorem leftPart (F : I → R2) (i : I) (h : ∀ j, j ≠ i → F j = 1)
    (A : Tensor I) (x y : Bits I) :
    part (tensor F*A) i x y = F i * part A i x y := by
  have t := rightPart (fun j => (F j)ᵀ) i
    (fun j a => by rw [h j a,Matrix.transpose_one]) Aᵀ y x
  rw [←transTensor,←Matrix.transpose_mul] at t
  rw [←Matrix.transpose_inj,Matrix.transpose_mul]
  exact t

end
end KSOuter