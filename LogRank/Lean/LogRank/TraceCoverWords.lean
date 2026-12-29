module

public import LogRank.TraceCoverTail

/-! Kraft counting for ordered words and the first moment of their description lengths. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.TraceCover

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q n r k h d m u l g a : ℕ}
open Angle Real
variable [Fintype X] [Fintype Y] [Fintype Z]
variable {t b c : ℝ} {f : X → Y → Bool} {z : X → Z → ℝ}

def weight (w : Z → ℕ) (p : Fin k → Z) := ∑ i, w (p i)

def light (w : Z → ℕ) (d k : ℕ) := univ.filter fun p : Fin k → Z => weight w p ≤ d

def energy (w : Z → ℕ) (v : Z → ℝ) := ∑ j, (w j:ℝ) * (v j)^2

def Kraft (w : Z → ℕ) : Prop := (∀ i, 1 ≤ w i) ∧ (∑ i, ((2:ℝ)⁻¹)^(w i)) ≤ 1

variable {w : Z → ℕ}

theorem Kraft.count (hw : Kraft w) (d k : ℕ) : (light w d k).card ≤ 2^d := by
  let b := (2:ℝ)⁻¹
  have hb : 0 ≤ b := by unfold b; norm_num
  have hq : b ≤ 1 := by unfold b; norm_num
  have h : ((light w d k).card:ℝ) * b^d ≤ 1 := calc
    _ = ∑ _p ∈ light w d k, b^d := by rw [sum_const,nsmul_eq_mul]
    _ ≤ ∑ p ∈ light w d k, b^(weight w p) := by
      exact sum_le_sum fun p hp => pow_le_pow_of_le_one hb hq (mem_filter.mp hp).2
    _ ≤ ∑ p : Fin k → Z, b^(weight w p) := by
      exact sum_le_sum_of_subset_of_nonneg (subset_univ _) fun p _ _ => pow_nonneg hb _
    _ = (∑ i, b^(w i))^k := by simp only [Fintype.sum_pow,prod_pow_eq_pow_sum,weight]
    _ ≤ 1 := pow_le_one₀ (sum_nonneg fun i _ => pow_nonneg hb _) hw.2
  rw [show b = (2:ℝ)⁻¹ from rfl,inv_pow,← div_eq_mul_inv,div_le_iff₀ (by positivity),one_mul] at h
  exact_mod_cast h

theorem split_sum (F : (Fin (k+1) → Z) → ℝ) :
    ∑ p, F p = ∑ j, ∑ p : Fin k → Z, F (Fin.cons j p) := by
  let e : Z × (Fin k → Z) ≃ (Fin (k+1) → Z) := Fin.consEquiv (fun _ => Z)
  rw [← Fintype.sum_prod_type']
  exact (Fintype.sum_equiv e _ _ fun _ => rfl).symm

theorem moment (w : Z → ℕ) (v : Z → ℝ) (k : ℕ) :
    ∑ p : Fin (k+1) → Z, (weight w p:ℝ) * ∏ i, (v (p i))^2 =
      (k+1:ℕ) * energy w v * (v ⬝ᵥ v)^k := by
  have h (l : ℕ) : (∑ p : Fin l → Z, ∏ i, (v (p i))^2) = (v ⬝ᵥ v)^l := by
    simp only [dotProduct,Fintype.sum_pow,sq]
  induction k with
  | zero =>
    simp [split_sum,weight,energy]
  | succ k ih =>
    rw [split_sum]
    have hw (j : Z) (p : Fin (k+1) → Z) :
        weight w (Fin.cons j p) = w j + weight w p := by
      simp only [weight,Fin.sum_univ_succ,Fin.cons_zero,Fin.cons_succ]
    have hv (j : Z) (p : Fin (k+1) → Z) :
        (∏ i, (v ((Fin.cons j p : Fin (k+1+1) → Z) i))^2) = (v j)^2 * ∏ i, (v (p i))^2 := by
      rw [Fin.prod_univ_succ]
      simp only [Fin.cons_zero,Fin.cons_succ]
    conv => lhs; simp only [hw,hv,Nat.cast_add,add_mul]
    have hh (j : Z) :
        (∑ p : Fin (k+1) → Z, ((w j:ℝ) * ((v j)^2 * ∏ i, (v (p i))^2)
         + (weight w p:ℝ) * ((v j)^2 * ∏ i, (v (p i))^2))) =
        w j * (v j)^2 * (v ⬝ᵥ v)^(k+1) +
        (v j)^2 * ((k+1:ℕ) * energy w v * (v ⬝ᵥ v)^k) := by
      rw [← h (k+1),← ih,Finset.mul_sum,Finset.mul_sum,← sum_add_distrib]
      refine sum_congr rfl fun p _ => ?_
      ring
    simp_rw [hh]
    rw [sum_add_distrib,← Finset.sum_mul,← Finset.sum_mul,
      show ∑ i, (v i)^2 = v ⬝ᵥ v by simp only [dotProduct,sq]]
    unfold energy
    push_cast
    ring

end LogRank.TraceCover
