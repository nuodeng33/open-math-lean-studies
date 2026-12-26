module

public import TR03.Overlap
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! Moment bounds for swaps of every fixed size. The factor two over
(h+1)(h+2) comes from the exact telescoping product of adjacent layers. -/
@[expose] public section
set_option autoImplicit false
noncomputable section
namespace TR03.Angle
open Matrix Finset
variable {ι : Type} [Fintype ι] [DecidableEq ι] {P : Sq ι} {S : Finset ι} {r d j : ℕ}

theorem layer_nonneg (P : Sq ι) (j : ℕ) : 0 ≤ layer j P :=
  sum_nonneg fun _ _ => sq_nonneg _

theorem finite_step {h H k : ℕ} (hd : 1 ≤ d) (hr : h + d ≤ r)
    (hH : h ≤ H) (hp : Projection P) (ht : P.trace = (r:ℝ)) (hn : k+r=Fintype.card ι) :
    ((h:ℝ)+1)*((h:ℝ)+3) * layer (r-(h+1)) P ≤
      ((r:ℝ) * (k+d+H:ℝ) * (d+2:ℝ) / d) * layer (r-h) P := by
  have hd' : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have hl : h ≤ r := by omega
  have hn' : (Fintype.card ι:ℝ) = k+(r:ℝ) := by exact_mod_cast hn.symm
  have hh := off_carry (m:=r-h) h hd (by omega) hp (by
    rw [ht,Nat.cast_sub hl,sub_add_cancel])
  rw [hn',show (r-h-1)=r-(h+1) by omega,
    show (k+(r:ℝ)) - ((r-h:ℕ):ℝ) + d = k+d+(h:ℝ) by rw [Nat.cast_sub hl]; ring] at hh
  rw [div_mul_eq_mul_div,le_div_iff₀ hd',mul_right_comm _ _ (d:ℝ)]
  refine hh.trans ?_
  have hx : ((r-h:ℕ):ℝ) ≤ r := by exact_mod_cast Nat.sub_le r h
  have hy : (h:ℝ) ≤ H := by exact_mod_cast hH
  have hz := layer_nonneg P (r-h)
  gcongr

theorem telescoping {H k : ℕ} (hd : 1 ≤ d)
    (hp : Projection P) (ht : P.trace = (r:ℝ)) (hn : k+r=Fintype.card ι)
    {h : ℕ} (hr : h+d ≤ r+1) (hH : h ≤ H+1) :
    ((h:ℝ)+1)*((h:ℝ)+2)*((h.factorial:ℝ)^2) * layer (r-h) P ≤
    2 * ((r:ℝ) * (k+d+H:ℝ) * (d+2:ℝ) / d)^h * layer r P := by
  induction h with
  | zero => norm_num
  | succ h ih =>
    have hi := ih (by omega) (by omega)
    have hs := finite_step (h:=h) (H:=H) hd (by omega) (by omega) hp ht hn
    let B := (r:ℝ) * (k+d+H:ℝ) * (d+2:ℝ) / d
    have hm := mul_le_mul_of_nonneg_left hi (show 0 ≤ B by unfold B;positivity)
    have hu := mul_le_mul_of_nonneg_left hs
      (show 0 ≤ ((h:ℝ)+1)*((h:ℝ)+2)*((h.factorial:ℝ)^2) by positivity)
    rw [Nat.factorial_succ,Nat.cast_mul,Nat.cast_succ,pow_succ _ h]
    unfold B at hm
    linarith only [hm,hu]


/-- Normalized sum over ordered pairs of size-r sets differing by h labels.
The factorials count the two independent orderings of each swap. -/
def meanSwap (P : Sq ι) (r k h : ℕ) :=
  (h.factorial:ℝ)^2 * shell P r (r-h) / (((r:ℝ)*k)^h * layer r P)

theorem meanSwap_two (P : Sq ι) (r k : ℕ) : meanSwap P r k 2 = meanTwo P r k := by
  norm_num [meanSwap,meanTwo,Nat.factorial]

theorem all_swaps {h k : ℕ} (hd : 1 ≤ d) (hr : h+d ≤ r+1) (hr₀ : 1 ≤ r) (hk : 1 ≤ k)
    (hp : Projection P) (ht : P.trace = (r:ℝ)) (hn : k+r=Fintype.card ι) :
    ((h:ℝ)+1)*((h:ℝ)+2) * meanSwap P r k h ≤
      2 * (((k:ℝ)+d+(↑(h-1):ℝ))/k * (((d:ℝ)+2)/d))^h := by
  have h₀ := shell_le hp ht (Nat.sub_le r h)
  have h₁ := telescoping (H:=h-1) hd hp ht hn hr (by omega)
  have h₂ : (0:ℝ) < d := Nat.cast_pos.mpr hd
  have h₃ : (0:ℝ) < k := Nat.cast_pos.mpr hk
  have h₄ : (0:ℝ) < r := Nat.cast_pos.mpr hr₀
  have h₅ := Cof.mass_positive hp ht
  unfold meanSwap
  rw [← mul_div_assoc]
  rw [div_le_iff₀ (by positivity),← mul_assoc]
  have hh := mul_le_mul_of_nonneg_left h₀
    (by positivity : 0 ≤ ((h:ℝ)+1)*((h:ℝ)+2)*((h.factorial:ℝ)^2))
  refine (hh.trans h₁).trans_eq ?_
  rw [← mul_assoc, mul_assoc (2:ℝ) _ (((r:ℝ)*k)^h),← mul_pow]
  congr 3
  field_simp

end TR03.Angle
