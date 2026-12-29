module

public import RankCompetition.TR05.JetOddHalfData

/-!
The longest receiver has width q. After the primary rectangle and
unused radial lists there is still room for a unit residual.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal.OddHalf

variable {l q C : ℕ}

theorem span (i : Fin (2*l+1)) :
    q ≤ (net l q).n i ∧ (net l q).n i ≤ q+1 := bounds i

theorem residual (i : Fin (2*l+1)) :
    (net l q).rem (2*q+1) i ≤ 1 ∧
    (0 < (net l q).rem (2*q+1) i → (net l q).n i = q+1) := by
  have := span (q:=q) i
  have := bounds (q:=q) (turn l i)
  unfold Net.rem
  rw [primary]
  omega

private theorem volume {s x : ℕ} (hl : 0 < l) (hlq : l ≤ q)
    (hc : 2*l+1+(2*q+1) ≤ C) (hs : s ≤ q+1) (hx : x ≤ q+1) :
    (2*q+1-x)*s + 1 + ((2*l+1)*q+l+1) ≤ (2*q+1-x)*(C-x)+x+s := by
  let w := 2*q+1-x
  have hw : q ≤ w ∧ w+x=2*q+1 := by unfold w; omega
  have h₀ := Nat.mul_le_mul_right (2*l+1-2) hw.1
  have h₁ := Nat.mul_le_mul_left w (show q+(2*l+1) ≤ C-x by omega)
  have h₂ := Nat.mul_le_mul_left (w-1) hs
  have hg (y : ℕ) : y*(2*l+1-2)+y*2 = y*(2*l+1) := by
    rw [← mul_add,show 2*l+1-2+2=2*l+1 by omega]
  have hv (y : ℕ) : (w-1)*y+y = w*y := by
    rw [← Nat.succ_mul,show (w-1).succ = w by omega]
  rw [mul_add] at h₁
  rw [mul_add,mul_one] at h₂
  rw [mul_comm (2*l+1) q]
  change w*s + 1 + (q*(2*l+1)+l+1) ≤ w*(C-x)+x+s
  have := hg w
  have := hg q
  have := hv s
  have := hv q
  omega

theorem budget (hl : 0 < l) (hlq : l ≤ q) (hc : 2*l+1+(2*q+1) ≤ C)
    (i : Fin (2*l+1)) :
    (net l q).charge (2*q+1) C i + (net l q).slack (2*q+1) i ≤ (2*q+1)*C := by
  have hne : i ≠ (net l q).f i := Ne.symm (second hl i)
  have hd : (net l q).f i ≠ turn l i := first hl (turn l i)
  have he : (net l q).slots i = (net l q).n (turn l i) := slot i
  let _ : DecidableEq (Fin (2*l+1)) := fun x y => Classical.propDecidable (x=y)
  have ht := sum_add_sum_compl ((net l q).busy i) (net l q).n
  have hb : (∑ j ∈ (net l q).busy i, (net l q).n j) =
      (net l q).n i + ((net l q).n ((net l q).f i) + (net l q).slots i) := by
    rw [Net.busy,incoming,sum_insert (by simp [hne,Ne.symm (first hl i)]),
      sum_insert (by simp [hd]),sum_singleton,he]
  rw [hb,mass] at ht
  have hp := volume hl hlq hc (show (net l q).slots i ≤ q+1 by
    rw [he]; exact (span _).2) (span (q:=q) ((net l q).f i)).2
  have hs : (net l q).n i * (net l q).rem (2*q+1) i + 1 +
      (net l q).slack (2*q+1) i ≤ (net l q).n i + 1 := by
    have h := Nat.mul_le_mul_left ((net l q).n i) (residual (q:=q) i).1
    rw [mul_one] at h
    unfold Net.slack
    split
    · rename_i h₀
      rw [h₀,mul_zero]
      omega
    · omega
  have hu : (2*q+1-(net l q).n ((net l q).f i))*(C-(net l q).n ((net l q).f i)) ≤
      (2*q+1)*C := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  dsimp only [Net.charge,Net.price]
  omega

end RankCompetition.TR05.Jet.Terminal.OddHalf
