module

public import LogRank.ForkLeft
public import LogRank.ForkTranslate

/-! One linear restriction for every subsequent test, priced only by two ordinary matrix ranks. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Fork

open Finset Real
open scoped Classical
open Matrix LogRank.Spread
variable {G L D : Type} [Fintype G] [Fintype L] [Fintype D] [AddCommGroup G]
variable {k n r t : ℕ} {a b : ℝ}

theorem cost_eq (k : ℕ) : 2*firstBill k = 4*((k:ℝ)+1)^2 * 4^k := by
  rw [firstBill,pow_succ,show (4:ℝ)^k = (2*2:ℝ)^k by norm_num,mul_pow]
  ring

theorem log_mono_nat (hi : n ≤ r) : log (n:ℝ) ≤ log (r:ℝ) := by
  rcases Nat.eq_zero_or_pos r with hr|hr
  · rw [hr,show n = 0 by omega]
  rcases Nat.eq_zero_or_pos n with hn|hn
  · rw [hn,Nat.cast_zero,log_zero]
    exact log_nonneg (by exact_mod_cast hr)
  exact log_le_log (by positivity) (by exact_mod_cast hi)

theorem ranked (p : Law (Cube n)) (k : ℕ) (hr : (orbit (walsh n) p).rank ≤ r) :
    ∃ A : Cube n →ₗ[ZMod 2] Cube n,
      log ((Fintype.card (Cube n):ℝ) / Fintype.card (LinearMap.range A)) ≤
        4*((k:ℝ)+1)^2 * 4^k * log (r:ℝ) ∧
    ∀ (D L : Type) [Fintype D] [Fintype L]
      (Q : Matrix D (Cube n × L) ℝ) (c : Cube n → D → ℝ) (f : Cube n → L → ℝ)
      (a : ℝ) (t : ℕ), 0 ≤ a → (translates f).rank ≤ t →
      (∀ g x l, (Qᵀ *ᵥ c (A g)) (x,l) = orbit (walsh n) p (A g) x * f (A g) l) →
      (∀ v : L → ℝ, power (fun g => signal (walsh n) p id Q v (A g)) ≤ a*(v ⬝ᵥ v)) →
      power (fun g => f (A g)) ≤ power (fun g => c (A g)) * a *
        exp (factor k (log (r:ℝ)) (log (t:ℝ))) := by
  obtain ⟨A,hc,hA⟩ := cross p k
  have h₀ := (rank_entropy (walsh n) p).trans (log_mono_nat hr)
  refine ⟨A,?_,?_⟩
  · rw [retained,← cost_eq]
    exact hc.trans (mul_le_mul_of_nonneg_left h₀
      (mul_nonneg (by norm_num) (zero_le_one.trans (bill_large k))))
  intro D L _ _ Q c f a t ha ht he hp
  let F := fun g => f (A g)
  let S := univ.filter fun z => fourier (walsh n) F z ≠ 0
  have hs : S.card ≤ t := (translate_rank (walsh n) F).trans
    ((translate_rank_linear A f).trans ht)
  have hout (y) (hy : y ∉ S) : fourier (walsh n) F y = 0 := by
    by_contra hn
    exact hy (mem_filter.mpr ⟨mem_univ _,hn⟩)
  have h1 := hA D L Q (fun g => c (A g)) F a S ha he hp hout
  rw [exp_neg,← div_eq_mul_inv,div_le_iff₀ (exp_pos _)] at h1
  apply h1.trans
  apply mul_le_mul_of_nonneg_left _ (mul_nonneg
    (mul_nonneg (by positivity) (sum_nonneg fun _ _ => Angle.nn _)) ha)
  exact exp_le_exp.mpr (div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left
    (add_le_add h₀ (log_mono_nat hs)) (by norm_num)) (by positivity))

end LogRank.Fork
