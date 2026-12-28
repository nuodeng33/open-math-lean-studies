module

public import LogRank.SpreadGain

/-! Arithmetic-mean bounds for distinct derivative columns. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Spread

open Finset Real
open scoped Classical
variable {A B C D I G : Type} [Fintype A] [Fintype B] [Fintype C] [Fintype D]
  [Fintype I] [Fintype G]

open Matrix Module LogRankConjecture ProductGrowth
variable {X Y : Type} [Fintype X] [Fintype Y]
variable {T : I → Y → Y} {ρ : Law I} {μ : Law Y}

def options (T : I → Y → Y) [AddCommGroup G] (w : Y → G) (i : I) :=
  univ.image (difference T w i)

theorem support_image (p : Law A) (f : A → G) :
    supp (law p f) ⊆ univ.image f := by
  intro x hx
  obtain ⟨a,_,rfl⟩ := law_witness (mem_supp.mp hx)
  exact mem_image_of_mem _ (mem_univ _)

theorem ln_le_avg (ρ : Law I) (f : I → ℝ) {k : ℝ} (hk : 0 < k)
    (hp : ∀ i, 0 < f i) (he : E ρ f ≤ k) : E ρ (fun i => log (f i)) ≤ log k := by
  have h : E ρ (fun i => log (f i)) ≤
      E ρ (fun i => log k + k⁻¹ * f i - 1) := by
    apply E_le
    intro i _
    have hs := log_le_sub_one_of_pos (div_pos (hp i) hk)
    rw [log_div (hp i).ne' hk.ne',div_eq_inv_mul] at hs
    linarith only [hs]
  rw [E_sub,E_add,E_const,E_const,E_mul] at h
  have hf := mul_le_mul_of_nonneg_left he (inv_nonneg.mpr hk.le)
  rw [inv_mul_cancel₀ hk.ne'] at hf
  linarith only [h,hf]

variable [AddCommGroup G] {w : Y → G} {K : ℕ}

theorem gain_bound (ht : Resets ρ μ T) (hk : 0 < K)
    (h : E ρ (fun i => ((options T w i).card:ℝ)) ≤ (K:ℝ)) :
    exp (257 * R (law μ w) (law μ w)) ≤ (K:ℝ)^514 := by
  have hl (i : I) : info μ (difference T w i) ≤ log ((options T w i).card:ℝ) :=
    entropy_supp _ (support_image μ _)
  have hp (i : I) : (0:ℝ) < (options T w i).card := by
    exact_mod_cast card_pos.mpr ((supp_ne _).mono (support_image μ (difference T w i)))
  have he := (E_le (p := ρ) (fun i _ => hl i)).trans
    (ln_le_avg _ _ (by positivity) hp h)
  have hh := entropy_gain ht w
  rw [← Real.exp_log (by positivity : (0:ℝ) < K),← exp_natCast_mul,exp_le_exp]
  push_cast
  linarith only [he,hh]

end LogRank.Spread
