module

public import LogRank.MotionSpectrum

/-! A dictionary of frequencies that depends only on the common matrix function. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Motion

open Finset Matrix Compression Moment Periods
open scoped Classical
variable {X Y Z Q : Type} {n k p q t h L d b c u m e r : ℕ}

variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {K H : AddSubgroup G} {B S U : Finset G}
variable {J : Type} [Fintype J] {F : G → Matrix J J ℝ} {v : G → J → ℝ}

def weight (F : G → Matrix J J ℝ) (a : G → ℝ) :=
  ∑ i, ∑ j, (∑ x, a x * F x i j)^2

def heavy (χ : I → G → ℝ) (F : G → Matrix J J ℝ) (p : ℕ) :=
  (univ.image χ).filter fun a => (Fintype.card G:ℝ)^2 ≤ 2^(2*p)*weight F a

theorem total (hχ : Signs χ) (F : G → Matrix J J ℝ) :
    (∑ i, weight F (χ i)) = (Fintype.card I:ℝ) * ∑ x, squareSize (F x) := by
  unfold weight squareSize
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun x j => ∑ k, F x j k ^ 2),
    Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  rw [sum_comm,sum_comm (s := univ) (t := univ) (f := fun x j => F x a j ^ 2),
    Finset.mul_sum]
  exact sum_congr rfl fun i _ => energy_formula hχ (fun x => F x a i)

theorem heavy_count [Nonempty I] (hχ : Signs χ) (hf : ∀ x, Contractive (F x)) (p : ℕ) :
    (heavy χ F p).card ≤ 2^(2*p) * Fintype.card J := by
  let A := heavy χ F p
  let v (i) (a) := if χ i = a then (Fintype.card G:ℝ)^2 else 0
  have hi (i) : (∑ a ∈ A, v i a) ≤ 2^(2*p)*weight F (χ i) := by
    simp only [v,sum_ite_eq]
    split
    next h => exact (mem_filter.mp h).2
    exact mul_nonneg (by positivity) (sum_nonneg fun _ _ => sum_nonneg fun _ _ => sq_nonneg _)
  have ha (a) (h : a ∈ A) :
      ∑ i, v i a = (Fintype.card I:ℝ)*Fintype.card G := by
    obtain ⟨j,_,hj⟩ := mem_image.mp (mem_filter.mp h).1
    have hr : ((indices χ a).card:ℝ) * Fintype.card G = (Fintype.card I:ℝ) := by
      exact_mod_cast repeats hχ ⟨j,hj⟩
    simp only [v,← sum_filter,sum_const,nsmul_eq_mul]
    rw [← hr,mul_assoc,← sq]
    rfl
  have hh := sum_le_sum (s := univ) (fun i _ => hi i)
  rw [sum_comm,sum_congr rfl ha,sum_const,nsmul_eq_mul,← Finset.mul_sum,total hχ] at hh
  have hu := hh.trans (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left (sum_le_card_nsmul _ _ _ (fun x _ => size_short (hf x)))
      (by positivity)) (by positivity))
  rw [card_univ,nsmul_eq_mul] at hu
  have h : (A.card:ℝ) ≤ (2:ℝ)^(2*p) * (Fintype.card J:ℝ) := by
    apply le_of_mul_le_mul_right _ (by positivity : (0:ℝ) < Fintype.card I * (Fintype.card G:ℝ))
    exact hu.trans_eq (by ring)
  exact_mod_cast h

end LogRank.Motion
