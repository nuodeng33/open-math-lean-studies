module

public import LogRank.TurnsExponent

/-! Even the exponent for exact rank with table-dependent order and message lengths is the same. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Turns

open Finset Real
open scoped Classical
variable {X Y U V : Type} {a b k m n d r s t w : ℕ} {f : X → Y → Bool}

open LogRankConjecture

/-- The table may choose its own first speaker and list of widths. -/
def Flexible (k r c : ℕ) : Prop :=
  ∀ (X Y : Type) [Fintype X] [Fintype Y] (f : X → Y → Bool),
    (commMatrix f).rank = r → ∃ l : List ℕ, l.length ≤ k ∧ l.sum ≤ c ∧
      (Play l f ∨ Play l (Function.swap f))

def least (k r : ℕ) := sInf {c : ℕ | Flexible k r c}

theorem flexible (hk : 1 ≤ k) (r : ℕ) : Flexible k r (price k r) := by
  obtain ⟨l,hl,hu,he⟩ := realizes hk r
  exact fun X Y _ _ f h => ⟨l,hl.le,he.le,Or.inl (hu X Y f h.le)⟩

theorem least_le (hk : 1 ≤ k) (r : ℕ) : least k r ≤ price k r :=
  Nat.sInf_le (s:={c : ℕ | Flexible k r c}) (flexible hk r)

theorem least_floor (hk : 1 ≤ k) (hr : 2*17^k ≤ r) :
    ((r:ℝ)+1)^(k:ℝ)⁻¹ ≤ 16*least k r := by
  have h : Flexible k r (least k r) :=
    Nat.sInf_mem (s:={c : ℕ | Flexible k r c}) ⟨_,flexible hk r⟩
  obtain ⟨X,_,_,f,_,hf,_,hh⟩ := hard_rank hk hr
  obtain ⟨l,hl,he,hm⟩ := h _ _ _ hf
  obtain ⟨i,_,ht,hb⟩ := hh l hl hm
  exact ht.trans (mul_le_mul_of_nonneg_left (Nat.cast_le.mpr (hb.trans he)) (by positivity))

open Filter Topology

theorem flexible_exponent (hk : 1 ≤ k) :
    Tendsto (fun r : ℕ => log ((least k r:ℝ)+1) / log ((r:ℝ)+1)) atTop (𝓝 (k:ℝ)⁻¹) := by
  have ht : Tendsto (fun r : ℕ => log ((r:ℝ)+1)) atTop atTop :=
    tendsto_log_atTop.comp (tendsto_atTop_mono
      (fun r : ℕ => le_add_of_nonneg_right (a := (r:ℝ)) zero_le_one)
      tendsto_natCast_atTop_atTop)
  have hl : Tendsto (fun r : ℕ => (k:ℝ)⁻¹ - log 16 / log ((r:ℝ)+1)) atTop (𝓝 (k:ℝ)⁻¹) := by
    simpa only [sub_zero] using
      ((tendsto_const_nhds (x:=(k:ℝ)⁻¹)).sub (ht.const_div_atTop (log 16)))
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' hl (exponent hk)
  · filter_upwards [eventually_ge_atTop (2*17^k),ht.eventually (eventually_gt_atTop 0)]
      with r hr hp
    have h := log_le_log (by positivity) ((least_floor hk hr).trans
      (mul_le_mul_of_nonneg_left (le_add_of_nonneg_right zero_le_one) (by norm_num)))
    rw [log_rpow (by positivity),log_mul (by positivity) (by positivity)] at h
    rw [sub_le_iff_le_add, ← add_div,le_div_iff₀ hp]
    linarith only [h]
  · filter_upwards with r
    exact div_le_div_of_nonneg_right
      (log_le_log (by positivity) (add_le_add (Nat.cast_le.mpr (least_le hk _)) le_rfl))
      (log_nonneg (by simp))

end LogRank.Turns
