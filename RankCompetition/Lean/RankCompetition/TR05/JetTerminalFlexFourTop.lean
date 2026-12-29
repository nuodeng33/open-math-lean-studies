module

public import RankCompetition.TR05.JetTerminalFlexFourPeak

/-!
For two primaries in the transition range the residual is zero or one.
Every terminal row has capacity at least its source length plus one.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

namespace Peak

variable (P : Peak B C r)
include P

theorem slot_limit (i : Fin 4) : (route r).slots i ≤ 2*P.m := by
  have ha : 3 ≤ 4 := by decide
  have hc := Last.split_sum (route r) i (Duo.distinct ha i) (Last.own ha r i)
    (Last.other ha r i) (Last.keep ha r i) (fun _ => 1)
  simp only [sum_const,card_univ,Fintype.card_fin,smul_eq_mul,mul_one] at hc
  have h := sum_le_sum (s:=(route r).F i) (fun j _ => (P.limits j).2.2.1)
  rw [sum_const,smul_eq_mul,show ((route r).F i).card=2 by omega] at h
  rw [Net.slots,inputs]
  exact h

theorem room (i : Fin 4) :
    (route r).n i+1 ≤ (B-(route r).n ((route r).f i))*(route r).gap C i := by
  let D := route r
  have hr := P.right
  have hm := P.middle
  have hh := P.length
  have hd := P.size
  have hk := P.large
  have hs : D.n i+D.n (D.f i)+D.slots i=r := slots i
  have he : 2*P.k ≤ D.n i+1 := (P.limits i).2.2.2.2
  have hj : D.n (D.f i) ≤ P.m := (P.limits _).2.2.1
  have hw : P.k ≤ B-D.n (D.f i) := by omega
  have hl : D.n i+3 ≤ D.gap C i + 2*P.k := by unfold Net.gap; omega
  have hlow : 2 ≤ D.gap C i := by omega
  have hprod := Nat.mul_le_mul_right (D.gap C i) hw
  change D.n i+1 ≤ (B-D.n (D.f i))*D.gap C i
  nlinarith only [hl,hprod,Nat.mul_le_mul_right (P.k-1) hlow,
    congrArg (·*D.gap C i) (show P.k-1+1=P.k by omega),show P.k-1+1=P.k by omega]

theorem ready (i : Fin 4) : Ready (route r) B C i := by
  let D := route r
  have ha : 3 ≤ 4 := by decide
  have hd : D.f i ≠ i := Duo.distinct ha i
  have ho : ∀ j, j ∉ D.F j := Last.own ha r
  have hf : D.f i ∉ D.F i := Last.other ha r i
  have hp := P.large
  have hb := P.middle
  have hs := P.size
  have he := P.length
  have ht : 4*B+2=r+4+B+(P.k-1) := by omega
  have hc := Last.sum_cost D i hd (ho i) hf (Last.keep ha r i) (count r)
    (fun j => (P.limits j).2.1) (s:=P.k-1) (by rw [Fintype.card_fin]; exact ht)
  have h₁ : D.n (D.f i) ≤ P.m ∧ P.m ≤ D.n (D.f i)+1 := by
    have h := P.limits (D.f i)
    exact ⟨h.2.2.1,h.2.2.2.1⟩
  have h₂ : D.n i ≤ P.m := (P.limits i).2.2.1
  have h₃ : D.n i+D.n (D.f i)+D.slots i=r := slots i
  have h₄ : D.slots i ≤ 2*P.m := P.slot_limit i
  have h₅ := idle_eq D i hd hf (ho (D.f i)) (m:=0) (by rw [add_zero,h₃]; exact (count r).symm)
  have hu : D.rem B i+D.n (D.f i)=P.m := by unfold Net.rem; omega
  have hu' : D.rem B i=0 ∨ D.rem B i=1 := by omega
  have hv : fee (D.n i) (D.rem B i) ≤ D.n i+1 := by
    rcases hu' with h|h <;> simp [fee,h]
  change Ready D B C i
  refine ⟨by omega,?_,by omega,.inl (by omega),?_⟩
  · unfold Net.low
    omega
  · rw [h₅,add_zero]
    exact hv.trans (P.room i)

end Peak

theorem two (hb : 4 ≤ B) (hr : C < r) (hd : r*(B+C+2) ≤ 4*B*C)
    (hl : 8*B-4 ≤ 3*r) (hu : 3*r < 8*B) (hc : B ≤ C) :
    ∃ D : Net (Fin 4), D.Flexible B C r := by
  obtain ⟨P⟩ := peak hb hr hd hl hu
  have ha : 3 ≤ 4 := by decide
  exact ⟨Peak.route r,pack _ (Peak.count r) (by rw [Fintype.card_fin];omega)
    (fun i => (P.limits i).1) (fun i => (P.limits i).2.1) (Duo.distinct ha)
    (Last.own ha r) (Last.other ha r) P.ready⟩

end Four

end RankCompetition.TR05.Jet.Terminal
