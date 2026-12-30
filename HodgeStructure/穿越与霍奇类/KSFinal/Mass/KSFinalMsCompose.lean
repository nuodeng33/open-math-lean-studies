import KSFinalMsReset

namespace KSFinal
noncomputable section
namespace Mass


open Standard
variable {I : Type} [Fintype I] [DecidableEq I] {n : ℕ}


def compose (u : I→ℚ) (p q : Fin n) (x : Tensors I n) : Tensors I n :=
  ∑ i, ∑ j, (u i*(u j)⁻¹) • put j i p (put j i q x)

omit [Fintype I] [DecidableEq I] in
theorem units (u : I→ℚ) (hu : ∀ i, u i*u i=1) (i : I) : u i≠0 := by
  intro hh
  have he := hu i
  rw [hh,zero_mul] at he
  contradiction

theorem same_slot (u : I→ℚ) (hu : ∀ i, u i≠0) (p : Fin n) (x : Tensors I n) :
    compose u p p x=x := by
  funext t
  have he (i j : I) :
      (u i*(u j)⁻¹)*put j i p (put j i p x) t =
      if t p=i ∧ i=j then x t else 0 := by
    by_cases h : t p=j
    · rw [put,ite_eq_left h,put,Function.update_self]
      by_cases h' : i=j
      · rw [← h'] at h ⊢
        rw [ite_eq_left rfl,mul_inv_cancel₀ (hu i),one_mul,Function.update_idem,
          ite_eq_left ⟨h,rfl⟩,← h,Function.update_eq_self]
      rw [ite_eq_right h',mul_zero,ite_eq_right (fun h'' => h' h''.2)]
    rw [put,ite_eq_right h,mul_zero,ite_eq_right (fun h' => h (h'.1.trans h'.2))]
  simp only [compose,Finset.sum_apply,Pi.smul_apply,smul_eq_mul,he,ite_and,
    Finset.sum_ite_irrel,Finset.sum_const_zero,Finset.sum_ite_eq,Finset.mem_univ,ite_true]

theorem other_slot (u : I→ℚ) (p q : Fin n) (h : p≠q) (x : Tensors I n) (t : Index I n) :
    compose u p q x t =
      ∑ j, if t p=j ∧ t q=j then (u j)⁻¹ * contract u p q x t else 0 := by
  rw [compose,Finset.sum_comm,Finset.sum_apply]
  apply Finset.sum_congr rfl
  intro j _
  rw [Finset.sum_apply]
  by_cases hp : t p=j
  · simp only [Pi.smul_apply,smul_eq_mul,put,ite_true,Function.update_of_ne h.symm,
      hp,true_and]
    by_cases hq : t q=j
    · rw [ite_eq_left hq,contract,Finset.mul_sum]
      apply Finset.sum_congr rfl
      intro i _
      rw [ite_eq_left hq,reset]
      ring
    simp [hq]
  simp [put,hp]

def pairEnergy (u : I→ℚ) (k : I) (p q : Fin n) (x : Tensors I n) :=
  ∑ t∈fibre p q k, contract u p q x t ^2

theorem contribution (u : I→ℚ) (hu : ∀ i, u i*u i=1) (k : I) (p q : Fin n) (h : p≠q) (x : Tensors I n) :
    dot x (compose u p q x) = pairEnergy u k p q x := by
  have hv (j) : (u j)⁻¹=u j := inv_eq_of_mul_eq_one_right (hu j)
  simp only [dot,other_slot u p q h x,hv,Finset.mul_sum,mul_ite,mul_zero]
  rw [Finset.sum_comm]
  calc
    _ = ∑ j, ∑ t∈fibre p q j, x t*(u j * contract u p q x t) := by
      apply Finset.sum_congr rfl
      intro j _
      rw [fibre,Finset.sum_filter]
    _ = ∑ j, ∑ t∈fibre p q k,
        x (reset t p q j)*(u j * contract u p q x (reset t p q j)) :=
      Finset.sum_congr rfl fun j _ =>
        sum_reset p q j k (fun t => x t*(u j * contract u p q x t))
    _ = _ := by
      rw [Finset.sum_comm,pairEnergy]
      apply Finset.sum_congr rfl
      intro t _
      simp only [contract_reset,pow_two]
      conv_rhs => lhs;rw [contract]
      rw [Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro j _
      ring

end Mass
end
end KSFinal
