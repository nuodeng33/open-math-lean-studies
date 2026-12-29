module

public import RankCompetition.TR05.JetDuoShiftProduce

/-!
Equal long axes, including aspect ratios arbitrarily close to one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Twin

open Circuit Circuit.EqualRows
variable {a b c p q s r m n t : ℕ}

/-- When the short axis is no longer small compared with the others,
six units of variation suffice. -/
theorem equal_wide (ha : 29 ≤ a) (hb : a ≤ b) (ht : 224 ≤ b) :
    Duo.Allocated b b a (b*b*a/(b+b+a-2)) := by
  let r := b*b*a/(b+b+a-2)
  let q := r/a
  let d := b+b+a-2
  have hd : 0 < d := by unfold d;omega
  have he : q=b*b/d := by
    unfold q r d
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (by omega : 0<a)]
  have hlo : q*d ≤ b*b := by rw [he];exact Nat.div_mul_le_self _ _
  have hhi : b*b < (q+1)*d := by
    rw [he,Nat.succ_mul]
    exact Nat.lt_div_mul_add hd
  have h₁ : b < 3*(q+1) := by
    apply Nat.lt_of_mul_lt_mul_right (a:=b)
    exact lt_of_lt_of_le hhi (by rw [mul_comm 3,mul_assoc];exact Nat.mul_le_mul_left _ (by unfold d;omega))
  have h₂ : 2*q+9 ≤ b := by
    apply Nat.le_of_mul_le_mul_right _ hd
    have hm := Nat.mul_le_mul_left b (show 2*b+27 ≤ d by unfold d;omega)
    nlinarith only [hm,hlo,show 9*d ≤ 27*b by unfold d;omega]
  have hs : r < (q+1)*a := by rw [Nat.succ_mul];exact Nat.lt_div_mul_add (by omega : 0<a)
  exact Duo.Narrow.fill (q:=q) (L:=6)
    ⟨by omega,le_rfl,by omega,by omega,by omega,by omega,Nat.div_mul_le_self _ _,Nat.div_mul_le_self _ _,hs⟩

theorem all_pairs (ha : 18 ≤ a) (hb : a ≤ b) (ht : 224 ≤ b) :
    Duo.Allocated b b a (b*b*a/(b+b+a-2)) := by
  by_cases h : 29 ≤ a
  · exact equal_wide h hb ht
  exact (Duo.balanced (by omega : 3 ≤ a) (by omega) le_rfl (by omega) (by omega : 160 ≤ b)).fill

end RankCompetition.TR05.Jet.Twin
