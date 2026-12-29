module

public import RankCompetition.TR05.JetDuoOrbit

/-!
Round the transfer on each edge to a square, paid for by the saving in each jet.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
namespace RankCompetition.TR05.Jet.Duo

variable {a b c h r q s : ℕ}

theorem first_cost {x y : ℕ} (hx : 0 < x) (hy : 0 < y) :
    (x-1)^2 + 2*x*y + (y-1)^2 = (x+y-1)^2+1 := by
  obtain ⟨u,rfl⟩ : ∃ u, x=u+1 := ⟨x-1,by omega⟩
  obtain ⟨v,rfl⟩ : ∃ v, y=v+1 := ⟨y-1,by omega⟩
  rw [Nat.add_sub_cancel,Nat.add_sub_cancel,show u+1+(v+1)-1=u+v+1 by omega]
  ring

theorem Large.fill (H : Large a b c r q) : Allocated a b c r := by
  have h₀ := H.min
  have ha := H.width
  have hb := H.wide
  have hab := H.order
  have hc := H.blocks
  let h := a+b-2
  have hh : 2*q ≤ h := by unfold h;omega
  have he : h+2=a+b := by unfold h;omega
  have ht : r*(h+c) ≤ a*b*c := by rw [show h+c=a+b+c-2 by omega];exact H.dimension
  have hw : 4*h ≤ (q-2)^2 := H.margin
  let f := turn hc
  let w (i : Fin c) := carry c h q (residue r (f i)) (residue r (f (f i)))
  let l (i : Fin c) := Nat.sqrt (w i)+1
  let D : Data (Fin c) := ⟨fun i => load q r i - l i,l,f,f⟩
  have ub (i) : w i ≤ h := carry_bound (by omega) hh (Nat.mod_lt _ (by omega)) (Nat.mod_lt _ (by omega))
  have hl (i) : 0 < l i ∧ l i ≤ q-2 := ⟨Nat.succ_pos _,(allowance h₀ hw (ub i)).2.2⟩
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
  · left
    have := hv (D.link i);have := hv (D.second i);have : D.l i ≤ q-2 := (hl i).2
    omega
  have hz (j) : c*load q r j + residue r j = r+residue r (f j) := step hc hr0 hr1 j
  have h₁ := account (by omega : 1 ≤ q) hh (by omega) hr0 ht (hz (f i)) (hz (f (f i)))
  have h₂ := (allowance h₀ hw (ub i)).1
  have h₃ := (allowance h₀ hw (ub (f i))).2.1
  have ht' : load q r (f (f i)) ≤ q+1 := by have := load_cases q r (f (f i));omega
  have h₄ := pay h₀ (by omega : load q r (f (f i)) ≤ a) (by omega : load q r (f (f i)) ≤ b)
    he (load_cases q r (f i)) (load_cases q r (f (f i))) hh h₁ h₂ h₃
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
