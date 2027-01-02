module

public import LogRank.QuartzBase
public import LogRank.QuartzError

/-! The grouped bound only needs the surplus count to dominate the error index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Quartz

open Matrix Jet Moment Compression MatchScale
variable {d h a t : ℕ}

private theorem marker_count (hd : 16 ≤ d) (hh : d ≤ h) (ha : 2 ≤ a) :
    (d+1)*(h*a)+1 ≤ 2^(2*(h*a)) := by
  have h₁ : d+1 ≤ h*a :=
    (show d+1 ≤ h*2 by omega).trans (Nat.mul_le_mul_left h ha)
  have h₂ : h*a+1 ≤ 2^(h*a) := Nat.lt_two_pow_self
  have hk : (d+1)*(h*a) ≤ h*a*(h*a) := Nat.mul_le_mul_right _ h₁
  rw [Nat.mul_comm 2,pow_mul]
  apply le_trans _ (Nat.pow_le_pow_left h₂ 2)
  nlinarith only [hk]

variable {H L Z : Type} [Fintype H] [Fintype L] [Fintype Z]
    {Q : Matrix Z (H × L) ℝ}

theorem complete (hd : 16 ≤ d) (hh : d ≤ h) (hl : 256*h ≤ length d)
    (hQ : Contractive Q) {v : H → ℝ} {w : L → ℝ}
    {B : Matrix H L ℝ} {c : Z → ℝ} (hv : v ⬝ᵥ v = 1) (hw : w ⬝ᵥ w = 1)
    (hB : Contractive Bᵀ) (h₁ : B *ᵥ w = v) (h₂ : Bᵀ *ᵥ v = w)
    (hq : ∀ i j, B i j = (Qᵀ *ᵥ c) (i,j)) (ht : 2 ≤ t)
    (hc : c ⬝ᵥ c ≤ ((t^d:ℕ):ℝ)^2) (ha : (t^d)^2 ≤ a) :
    ∃ k, Match.mass k ≤ (2*((t^d:ℕ):ℝ)^2)^((d+1)*(h*a)) ∧
      Match.mass ((Quartz.detector d h Q a)ᵀ *ᵥ k - Match.pure v w (length d*(d*a))) ≤
         1/2^(d*a) := by
  let E := B - vecMulVec v w
  have hb : B = E + vecMulVec v w := (sub_add_cancel _ _).symm
  have he := Match.sub_pair_left hv h₂
  have hf := Match.sub_pair_right hw h₁
  have hE := Match.contract_sub_pair hw h₁ hB
  have hs : Match.mMass E ≤ ((t^d:ℕ):ℝ)^2 := by
    unfold E
    rw [Match.mMass_sub hv hw h₁,Match.mMass_eq hq]
    exact (sub_le_self _ zero_le_one).trans ((Match.contract_transpose hQ c).trans hc)
  have hp : 2 ≤ (t^d)^2 :=
    (ht.trans (Nat.le_self_pow (by omega : d ≠ 0) t)).trans (Nat.le_self_pow (by decide) _)
  have hsq : 1 ≤ ((t^d:ℕ):ℝ)^2 := by exact_mod_cast (by omega : 1 ≤ (t^d)^2)
  have ha' : (t^d)^2 ≤ h*a := ha.trans (Nat.le_mul_of_pos_left _ (by omega))
  have hr : Match.mMass E ≤ ((h*a:ℕ):ℝ) := hs.trans (by exact_mod_cast ha')
  have hi := Quartz.active_card hd hl a
  refine ⟨Match.witness c v w E (Quartz.active d h a) (d*(h*a)),?_,?_⟩
  · simpa only [hi] using
      Match.mass_witness_le hv hw hsq hc hs (Quartz.active d h a) (d*(h*a))
  rw [Quartz.detector,Match.mass_diff hq hb]
  have hg : 128*(Quartz.active d h a).card ≤ length d*(d*a) := by
    rw [hi]; exact space hd hl a
  have hm : (Quartz.active d h a).card + 1 ≤ 2^(2*(h*a)) := by
    rw [hi]; exact marker_count hd hh (hp.trans ha)
  have hj : h*a ≤ (Quartz.active d h a).card - d*(h*a) := by
    rw [hi,Nat.add_mul,Nat.one_mul,Nat.add_sub_cancel_left]
  exact (grouped_error hv hw hb he hf hE hr hg hm hj).trans
    (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_right₀ (by norm_num) (Nat.mul_le_mul_right a hh)))

end LogRank.Quartz
