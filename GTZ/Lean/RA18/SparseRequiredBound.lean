module

public import RA18.SparseRequiredOrientation
public import Mathlib.LinearAlgebra.Matrix.Rank
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! An exterior nonpositive subspace has dimension strictly below the number of omitted labels. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace RA18.Weight.Universal
open Matrix Finset
variable {ι : Type} [Fintype ι] {r m : ℕ}
    {A : Matrix ι (Fin r) ℝ} {w : ι → ℝ} {I : Finset ι}

variable [DecidableEq ι] {U : Frame r m}

namespace Data
variable (Q : Data A w)

theorem energy (I : Finset ι) :
    (∑ S, Q.p S * sq (fun i : I => Q.b i.val S)) =
      ((I.card:ℝ)-∑ i, w i) + ∑ S, Q.p S * sq (fun j : ↥Iᶜ => Q.q j.val S) := by
  simp only [sq,mul_sum]
  rw [sum_comm,sum_comm (s := univ) (t := (univ : Finset ↥Iᶜ))]
  simp_rw [Q.b_sq,Q.q_sq]
  rw [sum_sub_distrib,sum_const,card_univ,Fintype.card_coe,nsmul_eq_mul,mul_one,
    show (∑ i : I, w i.val) = ∑ i ∈ I, w i from sum_attach I w,
    show (∑ j : ↥Iᶜ, w j.val) = ∑ j ∈ Iᶜ, w j from sum_attach Iᶜ w,
    ← sum_add_sum_compl I w]
  ring

include Q in
theorem nonpositive_bound (hm : 1 ≤ m) (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) : m < I.card := by
  have hi : Function.Injective (left A w I * U).mulVecLin := Q.nonpositive_inj hu hn
  have hc := LinearMap.finrank_le_finrank_of_injective hi
  rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe] at hc
  by_contra! he
  have hs := (LinearMap.injective_iff_surjective_of_finrank_eq_finrank (by
    rw [Module.finrank_pi,Module.finrank_pi,Fintype.card_fin,Fintype.card_coe]
    exact le_antisymm hc he)).mp hi
  have hh (S : Tests A w) :
      sq (fun i : I => Q.b i.val S) ≤ sq (fun j : ↥Iᶜ => Q.q j.val S) := by
    let b := fun i : I => Q.b i.val S
    let q := fun j : ↥Iᶜ => Q.q j.val S
    obtain ⟨v,hv⟩ := hs b
    change (left A w I * U) *ᵥ v = b at hv
    rw [← mulVec_mulVec] at hv
    have hg := hn v
    rw [Q.slack,hv,sub_nonpos] at hg
    have hq : b ⬝ᵥ (left A w I *ᵥ (U *ᵥ v)) + q ⬝ᵥ (right A w I *ᵥ (U *ᵥ v)) = 0 :=
      Q.relation I S (U *ᵥ v)
    rw [hv,← sq_dot,add_eq_zero_iff_eq_neg] at hq
    change sq b ≤ sq q
    rcases (sq_nonnegative b).eq_or_lt with h|h
    · exact h.symm.trans_le (sq_nonnegative _)
    apply le_of_mul_le_mul_right _ h
    have hcs : (q ⬝ᵥ (right A w I *ᵥ (U *ᵥ v)))^2 ≤ sq q * sq (right A w I *ᵥ (U *ᵥ v)) :=
      sum_mul_sq_le_sq_mul_sq univ _ _
    exact (show sq b * sq b = (q ⬝ᵥ (right A w I *ᵥ (U *ᵥ v)))^2 by
      rw [← pow_two,hq,neg_sq]).le.trans
        (hcs.trans (mul_le_mul_of_nonneg_left hg (sq_nonnegative _)))
  have hb := sum_le_sum (s := univ) fun S _ => mul_le_mul_of_nonneg_left (hh S) (Q.cert.nonneg S)
  rw [Q.energy] at hb
  have hh' : (1:ℝ) ≤ I.card := by exact_mod_cast hm.trans hc
  linarith only [hb,Q.budget,hh']

omit [DecidableEq ι] in
theorem coeff_value {u : I → ℝ} {S : Tests A w} {i : I} (h : i.val ∈ S.val) :
    Q.coeff u S i * w i.val =
      u i * Real.sqrt (w i.val) * (A *ᵥ Q.z S) i.val := by
  have hp := Q.hm.pos i.val
  have hq := Real.sqrt_pos.mpr hp
  have he : Joint.select S.val w i.val = 1 - w i.val := by simp [Joint.select,h]
  rw [coeff,pay,b,dev,he,val]
  field_simp
  rw [Real.sq_sqrt hp.le]
  ring

theorem orientation (hc : I.card = m+1) (hu : Function.Injective U.mulVec)
    (hn : ∀ z, gap A w Iᶜ (U *ᵥ z) ≤ 0) :
    ∃ (S : Tests A w) (v : I → ℝ), 0 < Q.p S ∧ I ⊆ S.val ∧
      (∀ i : I, 0 < v i * (A *ᵥ Q.z S) i.val) ∧
      ∀ x, ∑ i : I, v i * (A *ᵥ (U *ᵥ x)) i.val = 0 := by
  obtain ⟨u,h₁,h₂,h₃⟩ := Q.nonpositive_normal hc hu hn
  obtain ⟨S,hp,hs⟩ := Q.chosen h₁ ((sub_lt_sub_left Q.budget _).trans_le (Q.beyond I h₁ h₃))
  have hz (i : I) : Q.coeff u S i ≠ 0 :=
    hs.elim (fun h => (h i).ne') (fun h => (h i).ne)
  have hi : I ⊆ S.val := fun i h => (Q.chosen_nonzero (hz ⟨i,h⟩)).1
  have hk (i : I) := Q.coeff_value (u := u) (hi i.property)
  have h (x) : ∑ i : I, u i * Real.sqrt (w i.val) * (A *ᵥ (U *ᵥ x)) i.val = 0 := by
    have he := h₂ x
    simpa only [dotProduct,left_eval,mul_assoc] using he
  rcases hs with hs|hs
  · exact ⟨S,fun i => u i * Real.sqrt (w i.val),hp,hi,
      fun i => (mul_pos (hs i) (Q.hm.pos _)).trans_eq (hk i),h⟩
  refine ⟨S,fun i => -(u i * Real.sqrt (w i.val)),hp,hi,fun i => ?_,fun x => ?_⟩
  · rw [neg_mul,← hk i]
    exact neg_pos.mpr (mul_neg_of_neg_of_pos (hs i) (Q.hm.pos _))
  simp only [neg_mul,sum_neg_distrib,h,neg_zero]

end Data

end RA18.Weight.Universal
