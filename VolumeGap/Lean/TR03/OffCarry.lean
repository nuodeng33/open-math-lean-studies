module

public import TR03.OffTop
public import TR03.LayerCarry
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! A fixed distance from the top is preserved under arbitrary sequences
of coordinate contractions. Keeping a free last rank sharpens the bound. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

open Cof

theorem off_carry {d m : ℕ} (e : ℕ) (hd : 1 ≤ d) (hdm : d ≤ m) :
    ∀ {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι}, Projection P →
      P.trace = (m:ℝ)+e →
      ((e:ℝ)+1)*((e:ℝ)+3)*(d:ℝ)*layer (m-1) P ≤
        (m:ℝ) * ((Fintype.card ι : ℝ) - (m:ℝ) + d) * (d+2:ℝ) * layer m P := by
  induction m, hdm using Nat.le_induction with
  | base =>
    intro ι _ _ P hp ht
    rw [sub_add_cancel]
    linarith only [mul_le_mul_of_nonneg_left (off_top e hd hp ht) (Nat.cast_nonneg (α := ℝ) d)]
  | succ m hdm ih =>
    intro ι _ _ P hp ht
    have hm : 1 ≤ m := hd.trans hdm
    have hi (i : ι) : ((e:ℝ)+1)*((e:ℝ)+3)*(d:ℝ) * energy m P i ≤
        (m:ℝ) * ((Fintype.card ι : ℝ) - (m+1:ℝ) + d) * (d+2:ℝ) * energy (m+1) P i := by
      by_cases hc : minor P {i} = 0
      · rw [energy_zero hp hc,energy_zero hp hc,mul_zero,mul_zero]
      have ht' : (contract P {i}).trace = (m:ℝ)+e := by
        rw [contract_trace hp hc,ht,card_singleton,Nat.cast_one,Nat.cast_succ];ring
      have hr := ih (contract_proj hp hc) ht'
      rw [Fintype.card_coe,card_compl,Nat.cast_sub (card_le_univ _),card_singleton,
        Nat.cast_one] at hr
      have hs := energy_contract hp hc (m-1)
      rw [Nat.sub_add_cancel hm] at hs
      rw [hs,energy_contract hp hc]
      linarith only [mul_le_mul_of_nonneg_left hr (sq_nonneg (minor P {i}))]
    have hs := sum_le_sum (s := univ) fun i _ => hi i
    rw [← mul_sum,← mul_sum,energy_sum,energy_sum,Nat.cast_succ] at hs
    rw [Nat.succ_sub_one,Nat.cast_succ]
    apply le_of_mul_le_mul_left _ (Nat.cast_pos.mpr (show 0 < m from hm) : (0:ℝ) < m)
    linarith only [hs]


theorem two_layers {m k : ℕ} (hd : 1 ≤ d) (hdm : d < m)
    (hp : Projection P) (ht : P.trace = (m:ℝ)) (hn : k+m=Fintype.card ι) :
    24 * (d:ℝ)^2 * layer (m-2) P ≤
      (m:ℝ)*(m-1:ℝ)*(k+d:ℝ)*(k+d+1:ℝ)*(d+2:ℝ)^2*layer m P := by
  have hm : 1 ≤ m := by omega
  have he : (Fintype.card ι : ℝ) = (k:ℝ) + m := by exact_mod_cast hn.symm
  have h₀ := off_carry 0 hd hdm.le hp (by simpa using ht)
  have h₁ := off_carry (m:=m-1) 1 hd (by omega) hp (by
    rw [Nat.cast_sub hm,Nat.cast_one,sub_add_cancel,ht])
  rw [he,Nat.cast_zero] at h₀
  rw [he,Nat.cast_sub hm,Nat.cast_one] at h₁
  have h₂ : (0:ℝ) ≤ ((m:ℝ)-1)*((k:ℝ)+d+1)*((d:ℝ)+2) := by
    have h := sub_nonneg.mpr (show (1:ℝ) ≤ m by exact_mod_cast hm)
    positivity
  have h₃ := mul_le_mul_of_nonneg_left h₀ h₂
  have h₄ := mul_le_mul_of_nonneg_left h₁ (by positivity : 0 ≤ 3*(d:ℝ))
  change _ * layer (m-1-1) P ≤ _
  linarith only [h₃,h₄]

end TR03.Angle
