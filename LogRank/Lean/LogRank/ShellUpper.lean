module

public import LogRank.LayersAll
public import LogRank.ShiftWeight

/-! Width at an arbitrary prescribed squared price, with no degree parameter in the final representation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Shell

open Finset Real
open scoped Classical
open Matrix Fork Halo Layers LogRankConjecture
variable {X Y I J : Type} {n d r k m : ℕ} {f : X → Y → Bool}
variable {a b s t : ℝ}

theorem rate_bound (ha : 1 ≤ a) (hr : (r:ℝ)+1 ≤ a*(d+1)) : rate r d ≤ a := by
  have hv : 0 < (volume r d:ℝ) := by exact_mod_cast volume_pos r d
  rw [rate,div_le_iff₀ hv,volume_succ,Nat.cast_add]
  by_cases hd : d ≤ r
  · have hh : (r.choose (d+1):ℝ) * (d+1) = (r.choose d:ℝ) * (r-d:ℝ) := by
      simpa only [Nat.cast_mul,Nat.cast_add,Nat.cast_one,Nat.cast_sub hd] using
        congrArg Nat.cast (α := ℕ) (β := ℝ) (Nat.choose_succ_right_eq r d)
    have hc : (r.choose d:ℝ) ≤ volume r d := by
      exact Nat.cast_le.mpr (single_le_sum (f := r.choose) (fun _ _ => Nat.zero_le _)
        (mem_range.mpr (Nat.lt_succ_self d)))
    have hl := mul_le_mul hc (show (r:ℝ) - d ≤ (a-1)*(d+1) by linarith)
      (sub_nonneg.mpr (Nat.cast_le.mpr hd)) hv.le
    apply le_of_mul_le_mul_right _ (show (0:ℝ) < d+1 by positivity)
    linarith only [hh,hl]
  rw [Nat.choose_eq_zero_of_lt (by omega : r < d+1), Nat.cast_zero,add_zero]
  exact le_mul_of_one_le_left hv.le ha

theorem volume_bound (ha : 1 ≤ a) (hr : (r:ℝ) ≤ a * d) (hd : 0 < d) :
    (volume r d:ℝ) ≤ (3*a)^d := by
  have h : (max r d : ℕ) ≤ a*(d:ℝ) := by
    rw [Nat.cast_max]
    exact max_le hr (le_mul_of_one_le_left (by positivity) ha)
  have hg : volume r d ≤ volume (max r d) d := by
    exact sum_le_sum fun i _ => Nat.choose_le_choose i (le_max_left _ _)
  have hu : (volume (max r d) d:ℝ) * (d:ℝ)^d ≤ (3*(max r d:ℕ):ℝ)^d := by
    unfold volume
    exact_mod_cast Translates.entropy_bits (le_max_right r d)
  apply (Nat.cast_le.mpr hg).trans
  apply le_of_mul_le_mul_right _ (show (0:ℝ) < (d:ℝ)^d by positivity)
  rw [← mul_pow]
  exact hu.trans (pow_le_pow_left₀ (by positivity) (by linarith) d)

theorem compress [Fintype X] [Fintype Y] [Nonempty Y]
    (f : X → Y → Bool) (hr : (commMatrix f).rank ≤ r)
    (ha : 1 ≤ a) (hk : (r:ℝ) + 1 ≤ a * k) :
    ∃ (n m : ℕ) (z : X → Fin n → ℝ) (u : X → Fin m → ℝ)
      (L : Y → Matrix (Fin m) (Fin n) ℝ),
      (n:ℝ) ≤ (3*a)^k ∧ (m:ℝ) ≤ (3*a)^k ∧ Reads f z u L a := by
  cases k with
  | zero => simp at hk; linarith [Nat.cast_nonneg (α := ℝ) r]
  | succ d =>
    have hs := volume_bound ha (by linarith : (r:ℝ) ≤ a * ((d+1:ℕ):ℝ)) (Nat.succ_pos d)
    push_cast at hk
    obtain ⟨n,m,z,u,L,_,_,hn,hm,h⟩ := full_read f hr d
    have hl : volume r d ≤ volume r (d+1) := by rw [volume_succ]; omega
    exact ⟨n,m,z,u,L,(Nat.cast_le.mpr hn).trans hs,(Nat.cast_le.mpr (hm.trans hl)).trans hs,
      h.input,h.output,fun y v => (h.cost y v).trans
        (mul_le_mul_of_nonneg_right (rate_bound ha hk) (Angle.nn _)),h.read⟩

end LogRank.Shell
