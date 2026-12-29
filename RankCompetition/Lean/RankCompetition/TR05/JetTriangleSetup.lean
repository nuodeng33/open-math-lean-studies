module

public import RankCompetition.TR05.JetTriangleBand

/-!
Derive a geometrically valid choice from the dimension bound, including quotient one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Triangle

variable {a b c h r q s x y u v m t z w k : ℕ}
/-- The dimension floor fixes both lengths and both unused widths. -/
theorem sizes (hc : 3 ≤ c) (ho : c ≤ a) (hl : a < b) (hw : b+2 ≤ a+c)
    (hq : 2 ≤ a*b/(a+b+c-2)) :
    ∃ q x y s, Sizes a b c q (top a b c) x y s := by
  let D := a+b+c-2
  let q := a*b/D
  let r := top a b c
  have hd : 0<D := by unfold D;omega
  have hu : q*D ≤ a*b := Nat.div_mul_le_self _ _
  have hn : a*b < (q+1)*D := by rw [Nat.succ_mul];exact Nat.lt_div_mul_add hd
  have hq' : r/c=q := by
    unfold r top q D
    rw [Nat.div_div_eq_div_mul,Nat.mul_div_mul_right _ _ (by omega : 0<c)]
  have hx : 2*q ≤ a := by
    have ht : 2*b ≤ D := by unfold D;omega
    apply Nat.le_of_mul_le_mul_right _ (by omega : 0 < b)
    rw [mul_comm 2,mul_assoc]
    exact (Nat.mul_le_mul_left _ ht).trans hu
  refine ⟨q,a-2*q,b-2*q,r%c,hc,ho,hl,hw,by omega,by omega,?_,
    Nat.mod_lt _ (by omega),hq,Nat.div_mul_le_self _ _,hn⟩
  have he := Nat.mod_add_div r c
  rw [hq'] at he
  change r = c*q + r%c
  omega

theorem first_list (hc : 3 ≤ c) (ho : c ≤ a) (hl : a < b) (hw : b+2 ≤ a+c)
    (ht : a*b/(a+b+c-2)<2) : Choice a b c (top a b c) := by
  have hx := (Nat.div_lt_iff_lt_mul (show 0<a+b+c-2 by omega)).mp ht
  have ha : a ≤ 4 := by
    by_contra! h
    have hl' : (a+1)*(a-2) ≤ b*(a-2) := Nat.mul_le_mul_right _ hl
    have he := congrArg (fun t => b*t) (show a-2+2=a by omega)
    have hz := congrArg (fun t => (a+1)*t) (show a-2+2=a by omega)
    nlinarith only [hl',hx,he,ho,hz,Nat.mul_le_mul_right a h,show a+b+c-2+2=a+b+c by omega]
  have hf : (a=3 ∧ b=4 ∧ c=3) ∨ (a=4 ∧ b=5 ∧ c=4) := by
    rcases (show a=3 ∨ a=4 by omega) with h|h <;> rw [h] at hx <;> omega
  rcases hf with ⟨rfl,rfl,rfl⟩|⟨rfl,rfl,rfl⟩ <;>
    exact ordinary (.inl (by decide +kernel))

theorem from_table (h : Covered 2 240)
    (hc : 3 ≤ c) (ho : c ≤ a) (hl : a < b) (hw : b+2 ≤ a+c) :
    Choice a b c (top a b c) := by
  by_cases ht : a*b/(a+b+c-2)<2
  · exact first_list hc ho hl hw ht
  obtain ⟨q,x,y,s,D⟩ := sizes hc ho hl hw (by omega)
  rcases lt_or_ge q 240 with hq|hq
  · exact D.medium h hq
  exact ordinary (D.big hq)

end RankCompetition.TR05.Jet.Triangle
