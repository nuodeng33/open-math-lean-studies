module

public import TR03.Border
public import TR03.Minors
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Squared principal minors of real projections. We count each ordered
two-step extension once, including all sets with singular first block. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03
open Matrix Finset
variable {ι : Type*} [Fintype ι] [DecidableEq ι] {P : Sq ι} {C : Finset ι} {k m : ℕ}

def layer (m : ℕ) (P : Sq ι) := ∑ I ∈ powersetCard m univ, minor P I ^ 2

theorem sum_twice (C : Finset ι) (i : ↥(Cᶜ : Finset ι)) (F : ι → ℝ) :
    ∑ j ∈ (insert i.val C)ᶜ, F j =
      ∑ j : ↥(Cᶜ : Finset ι), if j.val ≠ i.val then F j.val else 0 := by
  refine Eq.trans ?_ (sum_finset_coe (fun j => if j ≠ i.val then F j else 0) Cᶜ).symm
  rw [← sum_filter]
  congr 1
  ext z
  simp [and_comm]

theorem two_cost (hc : minor P C ≠ 0) (i : ↥(Cᶜ : Finset ι)) :
    ∑ j ∈ (insert i.val C)ᶜ, minor P (insert j (insert i.val C)) ^ 2 =
      minor P C ^ 2 * ∑ j, Projection.pairArea (contract P C) i j ^ 2 := by
  rw [sum_twice C i,mul_sum]
  refine sum_congr rfl fun j _ => ?_
  by_cases h : j.val = i.val
  · have he : j = i := Subtype.ext h
    subst j
    simp [Projection.pairArea]
  rw [ite_eq_left h,minor_two hc i j (fun he => h (he ▸ rfl)),mul_pow]

theorem local_layers (h : Projection P) (C : Finset ι) (ht : P.trace = C.card + (2:ℝ)) :
    3 * (∑ i ∈ Cᶜ, minor P (insert i C) ^ 2) ≤
      2 * (Cᶜ.card : ℝ) * ∑ i ∈ Cᶜ, ∑ j ∈ (insert i C)ᶜ,
        minor P (insert j (insert i C)) ^ 2 := by
  by_cases hc : minor P C = 0
  · have hz (i : ι) : minor P (insert i C) = 0 :=
      singular_extension h.psd hc (subset_insert _ _)
    simp only [hz,ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,sum_const_zero,mul_zero]
    positivity
  have hR := contract_proj h hc
  have htR : (contract P C).trace = 2 := by rw [contract_trace h hc,ht]; ring
  have hL := hR.layers_two htR
  rw [Fintype.card_coe] at hL
  rw [← sum_attach Cᶜ,← sum_attach Cᶜ]
  simp only [minor_one hc,two_cost hc,mul_pow,← mul_sum,attach_eq_univ]
  linarith only [mul_le_mul_of_nonneg_left hL (sq_nonneg (minor P C))]

theorem layer_ineq (h : Projection P) (ht : P.trace = m+2) (hn : k+(m+2) = Fintype.card ι) :
    3 * layer (m+1) P ≤ 2 * (k+2 : ℝ) * (m+2 : ℝ) * layer (m+2) P := by
  have hi : ∀ C ∈ powersetCard m (univ : Finset ι),
      3 * (∑ i ∈ Cᶜ, minor P (insert i C) ^ 2) ≤
        2 * (k+2 : ℝ) * ∑ i ∈ Cᶜ, ∑ j ∈ (insert i C)ᶜ,
          minor P (insert j (insert i C)) ^ 2 := by
    intro C hC
    have he := (mem_powersetCard.mp hC).2
    have hl := local_layers h C (by rw [he,ht])
    rwa [card_compl,he,show Fintype.card ι - m = k+2 by omega,Nat.cast_add,Nat.cast_ofNat] at hl
  have he := sum_le_sum hi
  rw [← mul_sum,← mul_sum,count_extensions (fun I => minor P I ^ 2),
    count_extensions (fun I => ∑ j ∈ Iᶜ, minor P (insert j I)^2),
    count_extensions (fun I => minor P I ^ 2),Nat.cast_add,Nat.cast_one] at he
  unfold layer
  apply le_of_mul_le_mul_left _ (by positivity : (0:ℝ) < m+1)
  linarith only [he]

end TR03
