module

public import LogRank.SparseStable
public import LogRank.RankDrop
import Mathlib.Analysis.MeanInequalitiesPow
import Mathlib.Analysis.Convex.SpecificFunctions.Basic

/-!
A weighted greedy choice of independent rows. Each column carries its own
lower bound for surviving one step. Keeping these bounds inside the sum
permits the usable fraction to depend on the mean error over all entries.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section

namespace LogRank.Greedy

open Finset
variable {X Y : Type} {k : ℕ}

/-- A product of k success rates 1-2δ loses at most 4kδ bits. -/
theorem cost_of_mean {δ : ℝ} {b : ℕ} (hn : 0 ≤ δ) (hd : 4*δ ≤ 1)
    (hb : (k:ℝ)*δ ≤ b) :
    (1 : ℝ) ≤ 2^(4*b) * (1-2*δ)^k := by
  have hl : 0 ≤ Real.log 2 := Real.log_nonneg (by norm_num)
  have hc := convexOn_exp.2 (Set.mem_univ (0:ℝ)) (Set.mem_univ (-Real.log 2))
    (show 0 ≤ 1-4*δ by linarith) (show 0 ≤ 4*δ by positivity) (by ring)
  simp only [smul_eq_mul,mul_zero,zero_add,Real.exp_zero,Real.exp_neg,
    Real.exp_log (by norm_num : (0:ℝ) < 2)] at hc
  have hm : Real.exp (4*δ*(-Real.log 2)) ≤ 1-2*δ := hc.trans (by ring_nf; exact le_rfl)
  calc
    _ = Real.exp 0 := Real.exp_zero.symm
    _ ≤ Real.exp (((4*b:ℕ):ℝ)*Real.log 2+(k:ℝ)*(4*δ*(-Real.log 2))) := by
      apply Real.exp_monotone
      push_cast
      nlinarith only [mul_nonneg (sub_nonneg.mpr hb) hl]
    _ = 2^(4*b)*Real.exp (4*δ*(-Real.log 2))^k := by
      rw [Real.exp_add, Real.exp_natCast_mul, Real.exp_natCast_mul,
        Real.exp_log (by norm_num : (0:ℝ) < 2)]
    _ ≤ _ := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (Real.exp_pos _).le hm k)
      (by positivity)

def rate (w : X → Y → ℝ) (S : Finset X) (y : Y) : ℝ :=
  max 0 (1 - (2 * ∑ x ∈ S, (1 - w x y)) / S.card)

theorem rate_nonneg (w : X → Y → ℝ) (S : Finset X) (y : Y) :
    0 ≤ rate w S y := le_max_left _ _

theorem rate_average (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hw' : ∀ x y, w x y ≤ 1) (S U : Finset X) (hs : S.Nonempty)
    (hu : U ⊆ S) (hh : S.card ≤ 2*U.card) (y : Y) :
    U.card * rate w S y ≤ ∑ x ∈ U, w x y := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hh' : (S.card:ℝ) ≤ 2*U.card := by exact_mod_cast hh
  let D := ∑ x ∈ S, (1 - w x y)
  have hd : 0 ≤ D := sum_nonneg fun x _ => sub_nonneg.mpr (hw' x y)
  have ha : ∑ x ∈ U, (1 - w x y) ≤ D :=
    sum_le_sum_of_subset_of_nonneg hu (fun x _ _ => sub_nonneg.mpr (hw' x y))
  rw [sum_sub_distrib, sum_const,nsmul_eq_mul,mul_one] at ha
  unfold rate
  rw [mul_max_of_nonneg _ _ (Nat.cast_nonneg _),mul_zero,max_le_iff]
  refine ⟨sum_nonneg (fun x _ => hw x y),?_⟩
  have he : D ≤ U.card * (2*D/S.card) := by
    rw [← mul_div_assoc, le_div_iff₀ hp]
    nlinarith only [mul_le_mul_of_nonneg_right hh' hd]
  rw [mul_sub,mul_one]
  exact (sub_le_sub_left he _).trans (sub_le_comm.mp ha)

theorem rate_total (w : X → Y → ℝ) {S : Finset X} {T : Finset Y}
    (hs : S.Nonempty) (ht : T.Nonempty) {δ : ℝ} (hd : 4*δ ≤ 1)
    (he : ∑ x ∈ S, ∑ y ∈ T, (1-w x y) ≤ δ*S.card*T.card) (k : ℕ) :
    T.card*(1-2*δ)^k ≤ ∑ y ∈ T, rate w S y ^ k := by
  have hp : (0:ℝ) < S.card := by exact_mod_cast card_pos.mpr hs
  have hn : (0:ℝ) < T.card := by exact_mod_cast card_pos.mpr ht
  have hm : ∑ y ∈ T, (1 - (2 * ∑ x ∈ S, (1 - w x y)) / S.card) ≤
      ∑ y ∈ T, rate w S y := sum_le_sum (fun y _ => le_max_right _ _)
  have hl : 1-2*δ ≤ (T.card:ℝ)⁻¹ * ∑ y ∈ T, rate w S y := by
    rw [le_inv_mul_iff₀ hn]
    apply le_trans _ hm
    simp_rw [div_eq_mul_inv]
    rw [sum_sub_distrib,sum_const,nsmul_eq_mul,mul_one,← sum_mul,← mul_sum,sum_comm,
      ← div_eq_mul_inv,
      le_sub_comm,div_le_iff₀ hp]
    nlinarith only [he]
  have hw : ∑ _y ∈ T, (T.card:ℝ)⁻¹ = 1 := by
    rw [sum_const,nsmul_eq_mul,mul_inv_cancel₀ hn.ne']
  have hc := Real.pow_arith_mean_le_arith_mean_pow T _ (rate w S)
    (fun _ _ => inv_nonneg.mpr hn.le) hw (fun y _ => rate_nonneg _ _ _) k
  rw [← mul_sum, ← mul_sum] at hc
  rw [← le_inv_mul_iff₀ hn]
  exact (pow_le_pow_left₀ (by linarith) hl _).trans hc

/-- With any nonnegative column weights, one available row preserves
at least the weighted sum of the per-column rates. -/
theorem rate_step (w : X → Y → ℝ) (hw : ∀ x y, 0 ≤ w x y)
    (hw' : ∀ x y, w x y ≤ 1) (S U : Finset X) (T : Finset Y) (hs : S.Nonempty)
    (hu : U ⊆ S) (hh : S.card ≤ 2*U.card) (p : Y → ℝ) (hp : ∀ y, 0 ≤ p y) :
    ∃ x ∈ U, (∑ y ∈ T, rate w S y * p y) ≤ ∑ y ∈ T, w x y * p y := by
  have hu' : U.Nonempty := card_pos.mp (by have := card_pos.mpr hs; omega)
  apply exists_le_of_sum_le (f := fun _ => ∑ y ∈ T, rate w S y * p y) hu'
  rw [sum_const,nsmul_eq_mul,mul_sum,sum_comm (s := U)]
  refine sum_le_sum fun y _ => ?_
  rw [← sum_mul,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (rate_average w hw hw' S U hs hu hh y) (hp y)

end LogRank.Greedy
