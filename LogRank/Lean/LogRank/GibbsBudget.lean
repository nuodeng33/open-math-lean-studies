module

public import LogRank.GibbsMixed

/-! The optimizing product law changes the two marginals by at
most 5/2 nats in total, even for arbitrarily rare errors. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Signal

open Finset LogRank.Positive Correlation SparsePhase
variable {X Y : Type} [Fintype X] [Fintype Y] [Nonempty X] [Nonempty Y]
    {f : X → Y → Bool} {b : Bool} {K k : ℕ} {e : ℝ} {p : X → ℝ} {q : Y → ℝ}

abbrev bad (f : X → Y → Bool) (b : Bool) : X → Y → ℝ :=
  fun x y => error f b x y

theorem gain_expect (hp : Law p) (hq : Law q) (f : X → Y → Bool)
    (b : Bool) (e : ℝ) (a : ℕ) :
    expectation (gain f b e a) p q = (a:ℝ)/2*(1-expectation (bad f b) p q/e) := by
  have he : mass (pair p q * gain f b e a) =
      (a:ℝ)/2*(mass (pair p q)-mass (pair p q*bad f b)/e) := by
    simp only [mass,box,← sum_sub_distrib,mul_sum,sum_div,gain,Pi.mul_apply,bad]
    exact sum_congr rfl fun _ _ => sum_congr rfl fun _ _ => by ring
  unfold expectation
  rw [he,mass_pair hp hq]
  have ht := area_pos X Y
  rw [mul_div_assoc,sub_div,div_self ht.ne',div_right_comm _ e]

theorem gain_uniform (h : Calibrated f b K k e) :
    value (gain f b e (Correlation.exponent K k)) 1 1 = 0 := by
  have he : expectation (bad f b) 1 1 = e := by
    rw [expectation,show pair (1:X → ℝ) (1:Y → ℝ) = 1 by funext i j; simp [pair],
      one_mul,show mass (bad f b) = e*area X Y from error_mass h,mul_div_cancel_right₀ _
        (area_pos _ _).ne']
  rw [value,gain_expect (uniform X) (uniform Y),he,div_self h.pos.ne']
  simp [div]

theorem Opt.budget (h : Calibrated f b K k e)
    (ho : Opt (gain f b e (Correlation.exponent K k)) p q) :
    2*(div p+div q) ≤ 5 ∧
      0 ≤ expectation (gain f b e (Correlation.exponent K k)) p q ∧
      expectation (gain f b e (Correlation.exponent K k)) p q ≤ 10 := by
  have hu := ho.best _ _ (uniform _) (uniform _)
  rw [gain_uniform h,value] at hu
  have he := tilted h ho.left ho.right (z := 1)
    (fun _ _ => ⟨zero_le_one,le_rfl⟩) le_rfl LogRank.Positive.Cost.one
  rw [mul_one,Real.log_one,zero_mul,add_zero] at he
  have hd := (div_le_iff₀ (area_pos X Y)).mpr he
  unfold expectation at *
  have hi := add_nonneg ho.left.div_nonneg ho.right.div_nonneg
  exact ⟨by linarith only [hu,hd],by linarith only [hi,hu],by linarith only [hu,hd]⟩

end LogRank.Signal
