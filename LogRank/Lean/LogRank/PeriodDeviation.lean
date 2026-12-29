module

public import LogRank.PeriodAverage

/-! Normalization of the dyadic matrix moment. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {A B I J G X Y : Type} [Fintype A] [Fintype B] [Fintype I] [Fintype J]
  [Fintype G] [Fintype X] [Fintype Y] {p q k t n : ℕ}


def sampleSize (q : ℕ) := (8192*q^2)^2

def centered (F : I → Matrix J J ℝ) (i : I) :=
  (2:ℝ)⁻¹ • (F i - mean univ F)

omit [Fintype J] in
theorem centered_sum [Nonempty I] (F : I → Matrix J J ℝ) :
    ∑ i, centered F i = 0 := by
  unfold centered
  rw [← Finset.smul_sum,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ]
  rw [mean,card_univ,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,sub_self,smul_zero]

theorem centered_short [Nonempty I] {F : I → Matrix J J ℝ}
    (hf : ∀ i, Contractive (F i)) (i : I) : Contractive (centered F i) :=
  half_diff (hf i) (mean_short univ_nonempty (fun j _ => hf j))

def deviation (F : I → Matrix J J ℝ) (t : A → I) :=
  mean univ (fun a => F (t a)) - mean univ F

omit [Fintype J] in
theorem centered_eq [Nonempty A] (F : I → Matrix J J ℝ) (t : A → I) :
    deviation F t = (2 / (Fintype.card A:ℝ)) • ∑ a, centered F (t a) := by
  unfold centered deviation
  rw [← Finset.smul_sum,sum_sub_distrib,sum_const,card_univ,← Nat.cast_smul_eq_nsmul ℝ,
    smul_smul,show 2 / (Fintype.card A:ℝ) * 2⁻¹ = (Fintype.card A:ℝ)⁻¹ by ring,
    smul_sub,smul_smul,inv_mul_cancel₀ (by positivity),one_smul]
  simp only [mean,card_univ]

omit [Fintype J] in
theorem deviation_symm {F : I → Matrix J J ℝ} (hs : ∀ i, (F i)ᵀ = F i) (t : A → I) :
    (deviation F t)ᵀ = deviation F t := by
  rw [deviation,transpose_sub,mean_symm _ _ hs,mean_symm _ _ (fun a => hs (t a))]

theorem moment [Nonempty A] [Nonempty I] {F : I → Matrix J J ℝ}
    (hc : ∀ i, Contractive (F i)) (q : ℕ) :
    avg (univ : Finset (A → I)) (fun t => ((deviation F t)^(2*q)).trace) ≤
      (2 / (Fintype.card A:ℝ))^(2*q) * ((Fintype.card A:ℝ)^q * (q:ℝ)^(2*q)) *
        (Fintype.card J:ℝ) := by
  have ht := trace_total (A := A) _ (centered_sum F) (centered_short hc) q
  simp only [avg,centered_eq,smul_pow,Matrix.trace_smul,smul_eq_mul,
    ← Finset.mul_sum,card_univ]
  rw [div_le_iff₀ (by positivity)]
  apply (mul_le_mul_of_nonneg_left ht (by positivity : (0:ℝ) ≤ (2 / (Fintype.card A:ℝ))^(2*q))).trans_eq
  ring

theorem sample_pos (hq : 0 < q) : 0 < sampleSize q := by unfold sampleSize;positivity

theorem scale_price (hq : 0 < q) :
    let a := (sampleSize q:ℝ)
    (2/a)^(2*q) * (a^q * (q:ℝ)^(2*q)) = (4096*(q:ℝ))⁻¹^(2*q) := by
  dsimp only
  rw [pow_mul,pow_mul (q:ℝ),pow_mul ((4096*(q:ℝ))⁻¹),← mul_pow,← mul_pow]
  apply congrArg (fun x : ℝ => x^q)
  unfold sampleSize
  push_cast
  field_simp
  ring

theorem mean_price [Nonempty I] {F : I → Matrix J J ℝ}
    (hc : ∀ i, Contractive (F i)) (hq : 0 < q) :
    avg (univ : Finset (Fin (sampleSize q) → I))
      (fun t => ((deviation F t)^(2*q)).trace) ≤
      (4096*(q:ℝ))⁻¹^(2*q) * (Fintype.card J:ℝ) := by
  have : Nonempty (Fin (sampleSize q)) := ⟨⟨0,sample_pos hq⟩⟩
  have h := moment (A := Fin (sampleSize q)) hc q
  rw [Fintype.card_fin,scale_price hq] at h
  refine le_trans (le_of_eq ?_) h
  congr 2
  exact Subsingleton.elim _ _

end LogRank.Periods
