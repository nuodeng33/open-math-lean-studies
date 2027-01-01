module

public import LogRank.SieveBalance

/-! Two different diagonal entries allow strict failure even when the reciprocal squared tolerance is an integer. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Sieve

open Finset Real
open scoped Classical
open Matrix Jet Moment Compression
variable {d t a e r : ℕ}
variable {H L I J Z Y : Type} [Fintype H] [Fintype L] [Fintype I] [Fintype J] [Fintype Z]
  {A : Y → Matrix H I ℝ} {F : Y → Matrix H J ℝ}
  {Q : Matrix Z (H × L) ℝ} {S : Matrix L I ℝ}
  {U V T : Finset Y}



theorem perturb {n : ℕ} (hn : 2 ≤ n) {τ W : ℝ}
    (ht : 0 < τ) (hu : (n:ℝ) * τ^2 = 1) (hp : 0 < W) (hw : W * τ^2 < n) :
    ∃ q : Fin n → ℝ, (∀ i, 0 ≤ q i) ∧ ∑ i, q i = 1 ∧
      τ^2 < ∑ i, (q i)^2 ∧ (∀ i, (q i)^2 ≤ W⁻¹) := by
  have hq : (τ^2)^2 < W⁻¹ := by
    rw [sq,lt_inv_comm₀ (by positivity) hp,← one_div,lt_div_iff₀ (by positivity)]
    rw [← mul_assoc]
    exact (mul_lt_mul_of_pos_right hw (by positivity : 0 < τ^2)).trans_eq hu
  have hb := Real.lt_sqrt_of_sq_lt hq
  obtain ⟨c,hc,hc'⟩ := exists_between (lt_min (show τ^2 < 2*τ^2 by nlinarith) hb)
  let i : Fin n := ⟨0,by omega⟩
  let j : Fin n := ⟨1,by omega⟩
  have hij : i ≠ j := by simp [i,j]
  let q : Fin n → ℝ := fun k => τ^2 + (if k = i then c-τ^2 else 0) -
    (if k = j then c-τ^2 else 0)
  have hbound (k) : 0 ≤ q k ∧ q k ≤ c := by
    have he := (lt_min_iff.mp hc').1
    unfold q
    split_ifs <;> constructor <;> nlinarith

  have hs : ∑ k, q k = 1 := by
    simp only [q,sum_sub_distrib,sum_add_distrib,sum_const,card_univ,Fintype.card_fin,
      nsmul_eq_mul,hu,sum_ite_eq',mem_univ,ite_true]
    ring
  refine ⟨q,fun k => (hbound k).1,hs,?_,?_⟩
  · have hg : 0 < ∑ k, (q k - τ^2)^2 := by
      refine sum_pos' (fun k _ => sq_nonneg _) ⟨i,mem_univ _,?_⟩
      have he : q i = c := by simp [q,hij]
      rw [he]
      exact sq_pos_of_pos (sub_pos.mpr hc)
    simp_rw [sub_sq] at hg
    rw [sum_add_distrib,sum_sub_distrib,← Finset.sum_mul,← Finset.mul_sum,hs,sum_const,
      card_univ,Fintype.card_fin,nsmul_eq_mul] at hg
    nlinarith only [hg,congrArg (fun x : ℝ => x * τ^2) hu]
  · intro k
    exact (pow_le_pow_left₀ (hbound k).1 ((hbound k).2.trans
      (lt_min_iff.mp hc').2.le) 2).trans_eq (sq_sqrt (by positivity))

end LogRank.Sieve
