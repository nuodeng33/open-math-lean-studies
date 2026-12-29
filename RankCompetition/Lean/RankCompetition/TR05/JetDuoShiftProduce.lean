module

public import RankCompetition.TR05.JetDuoProduce
public import RankCompetition.TR05.JetDuoShiftNear

/-!
The offset cancels out of the row cost, while the relative width is the only spacing constraint.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}
variable {L : ℕ}

theorem Narrow.fill (H : Narrow a b c r q L) : Allocated a b c r := by
  have h₀ := H.min
  have ha := H.width
  have hb := H.step
  have hab := H.order
  have hc := H.blocks
  let h := a+b-2
  have hh : 2*q ≤ h := by unfold h;omega
  have he : h+2=a+b := by unfold h;omega
  have ht : r*(h+c) ≤ a*b*c := by rw [show h+c=a+b+c-2 by omega];exact H.dimension
  have hw : h < (L+1)*(q-2-L) := H.margin
  let f := turn hc
  let w (i : Fin c) := shiftBase q L ^ 2 + carry c h q (residue r (f i)) (residue r (f (f i)))
  let l (i : Fin c) := Nat.sqrt (w i)+1
  let D : Data (Fin c) := ⟨fun i => load q r i - l i,l,f,f⟩
  have ub (i : Fin c) : shiftBase q L ≤ Nat.sqrt (w i) ∧ Nat.sqrt (w i) ≤ (q-2)/2 ∧
      (Nat.sqrt (w i))^2 ≤ w i ∧ w i ≤ (Nat.sqrt (w i))^2+(q-2) ∧ Nat.sqrt (w i)+1 ≤ q-1 :=
    shifted h₀ hb (lt_of_le_of_lt
      (carry_bound (by omega) hh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))) hw)
  have hl (i) : 0 < l i ∧ l i ≤ q-1 := ⟨Nat.succ_pos _,(ub i).2.2.2.2⟩
  have hp (i) : 0 < D.p i := by
    change 0 < load q r i-l i
    have := load_cases q r i
    have := hl i
    omega
  have eq (i) : D.size i = load q r i := by
    change load q r i-l i+l i=load q r i
    have := load_cases q r i
    have := hl i
    omega
  have hr0 := H.base
  have hr1 := H.top
  have htotal : ∑ i, D.size i = r := by simp_rw [eq];exact load_sum hc hr0 hr1
  have hv (i) : D.size i ≤ q+1 := by rw [eq];have := load_cases q r i;omega
  refine ⟨Fin c,inferInstance,D,Fintype.card_fin _,fun i => ⟨hp i,(hl i).1⟩,htotal,?_,
    distinct hc,distinct hc,period hc,fun i => ?_,fun i => ?_,fun i => ?_⟩
  · rw [Fintype.card_fin]
    exact lt_of_lt_of_le (Nat.mul_lt_mul_of_pos_right (by omega : 2 < q) (by omega)) hr0
  · have := hv i;have := hv (D.f i);omega
  · right
    have h₁ := hv (D.link i)
    have h₂ := hv (D.second i)
    have h₃ : D.l i ≤ D.l (D.link i) + L := by
      change Nat.sqrt (w i)+1 ≤ Nat.sqrt (w (D.link i))+1+L
      have h₄ := (ub i).2.1
      have h₅ := (ub (D.link i)).1
      unfold shiftBase at h₅
      omega
    unfold Data.size at h₁ h₂ ⊢
    omega
  have hz (j) : c*load q r j + residue r j = r+residue r (f j) := Duo.step hc hr0 hr1 j
  have h₁ := account (by omega : 1 ≤ q) hh (by omega) hr0 ht (hz (f i)) (hz (f (f i)))
  have h₂ := (ub i).2.2.1
  have h₃ := (ub (f i)).2.2.2.1
  have h₁' : r+q+(2*q-1)*load q r (f i)+(h-2*q)*load q r (f (f i))+w i ≤ a*b+w (f i) := by
    unfold w;omega
  have ht' : load q r (f (f i)) ≤ q+1 := by have := load_cases q r (f (f i));omega
  have h₄ := pay h₀ (by omega : load q r (f (f i)) ≤ a) (by omega : load q r (f (f i)) ≤ b)
    he (load_cases q r (f i)) (load_cases q r (f (f i))) hh h₁' h₂ h₃
  have hw' (j) : D.first j + D.last j = (load q r j - 1)^2+1 := by
    rw [← eq,Data.size]
    exact first_cost (hp j) (hl j).1
  have hlast (j) : D.last j = (Nat.sqrt (w j))^2 := by
    change (Nat.sqrt (w j)+1-1)^2=_
    rw [Nat.add_sub_cancel]
  have hy : D.size (D.second i) ≤ r :=
    (hv _).trans (le_trans (by omega : q+1 ≤ q*3) ((Nat.mul_le_mul_left q hc).trans hr0))
  have hg : D.size (D.second i) = load q r (f (f i)) := eq _
  have hm : D.first (D.link i) + (Nat.sqrt (w (f i)))^2 = (load q r (f i) - 1)^2+1 :=
    by rw [← hlast];exact hw' _
  rw [hg,hlast]
  omega

end RankCompetition.TR05.Jet.Duo
