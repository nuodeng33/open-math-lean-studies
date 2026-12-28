module
public import Ch6Upper.SevenFlagHistoryTerminal
public import Ch6Upper.SevenFlagChartGeneric
public import Ch6Upper.Ch6SevenFlagAccount
public import Ch6Upper.Ch6SevenFlagHistoryCompress

@[expose] public section

namespace MF25.SevenFlag
open Polynomial MultiplicationBudget MultiplicationBudget.Degree30
open BudgetAsymptotics.Circuit ReverseBounds KhanBounds
noncomputable section

/-- The order is exactly the original coefficient chart:
four Q/R, five H, sixteen B1/B2, rho and alpha, then three six-vectors. -/
def flagPack (p : FlagPrefix) (a b c d : Fin 4→ℝ) (α ρ : ℝ)
    (G J L : Fin 6→ℝ) : Fin 45→ℝ :=
  ![p.t,p.a,p.b,p.c,p.w,p.v,p.u,p.z,p.y,
    a 0,a 1,a 2,a 3,b 0,b 1,b 2,b 3,c 0,c 1,c 2,c 3,d 0,d 1,d 2,d 3,
    ρ,α,G 0,G 1,G 2,G 3,G 4,G 5,J 0,J 1,J 2,J 3,J 4,J 5,L 0,L 1,L 2,L 3,L 4,L 5]

theorem flagPack_phys (p : FlagPrefix) (a b c d : Fin 4→ℝ) (α ρ : ℝ)
    (G J L : Fin 6→ℝ) :
    let w := flagPack p a b c d α ρ G J L
    let lin := fun a : Fin 6→ℝ =>
      C (a 0)+C (a 1)*X+C (a 2)*X^2+C (a 3)*p.Q+C (a 4)*p.R+C (a 5)*p.H
    flagDPhys w=p.B c d-p.B a b ∧
    flagYPhys w=C α*((p.B a b+C ρ*(p.B c d-p.B a b)+lin G)*
      ((p.B c d-p.B a b)+lin J))+lin L ∧ w 26=α := by
  dsimp only
  have hQ : flagQPhys (flagPack p a b c d α ρ G J L)=p.Q := by simp [flagQPhys,flagPack,FlagPrefix.Q,QFlag]
  have hR : flagRPhys (flagPack p a b c d α ρ G J L)=p.R := by simp [flagRPhys,flagPack,FlagPrefix.R,RFlag]
  have hH : flagHPhys (flagPack p a b c d α ρ G J L)=p.H := by
    unfold flagHPhys
    rw [hR,hQ]
    simp [flagPack,flagPolyLin,FlagPrefix.H,HFlag,FlagPrefix.Q,FlagPrefix.R]
    ring
  have hB1 : flagB1Phys (flagPack p a b c d α ρ G J L)=p.B a b := by
    unfold flagB1Phys flagTPhys
    rw [hH,hQ,hR]
    simp [flagPack,flagPolyLin,FlagPrefix.B,FlagPrefix.Factor]
    ring
  have hB2 : flagB2Phys (flagPack p a b c d α ρ G J L)=p.B c d := by
    unfold flagB2Phys flagTPhys
    rw [hH,hQ,hR]
    simp [flagPack,flagPolyLin,FlagPrefix.B,FlagPrefix.Factor]
    ring
  have hD : flagDPhys (flagPack p a b c d α ρ G J L)=p.B c d-p.B a b := by
    rw [flagDPhys,hB1,hB2]
  refine ⟨hD,?_,by simp [flagPack]⟩
  unfold flagYPhys flagFPhys flagGPhys flagWPhys
  rw [hB1,hD,hQ,hR,hH]
  simp [flagPack,flagPolyLin]
  ring

theorem flag44Values_coeff (w : Fin 45→ℝ) (i : Fin 45) :
    flag44Values w i = (flagYPhys w).coeff i.val := by
  rw [←(flag44Parts_eq_physical w).1,read_coeff]
  rfl

theorem flag44Lambda_coeff (w : Fin 45→ℝ) : flag44Lambda w = (flagDPhys w).coeff 20 := by
  rw [←(flag44Parts_eq_physical w).2,read_coeff]
  rfl

theorem actual_flag_chart_of_trail {V : Space ℝ} {s : State} {Y : ℝ[X]}
    (h : ActualTrail V s) (he : s.path=onlyPath) (hY : Y∈V) (hYd : Y.natDegree=44) :
    flag44HasChart (fun i=>Y.coeff i.val) := by
  obtain ⟨p,a,b,c,d,α,ρ,G,J,L,hα,hLam,hG,hJ,hL,hY'⟩ := actual_flag_terminal h he hY hYd
  obtain ⟨G',hG'⟩ := p.W_repr G hG
  obtain ⟨J',hJ'⟩ := p.W_repr J hJ
  obtain ⟨L',hL'⟩ := p.W_repr L hL
  let x := flagPack p a b c d α ρ G' J' L'
  obtain ⟨hD,hout,ha⟩ := flagPack_phys p a b c d α ρ G' J' L'
  have hYx : flagYPhys x=Y := by rw [hY',hG',hJ',hL'];exact hout
  refine ⟨x,?_,?_,?_⟩
  · rw [flag44Lambda_coeff];rw [hD];exact hLam
  · exact ha.trans_ne hα
  · intro i;rw [flag44Values_coeff,hYx]

/-- Every original real output has a finite raw cap; no cap is imposed
on the circuit beyond its actual seven gates. -/
theorem flag_capped_raise {V : Space ℝ} {p : ℝ[X]} {n b B : ℕ}
    (h : Capped b V n p) (hb : b≤B) : Capped B V n p := by
  induction h with
  | finish hp => exact .finish hp
  | gate hf hg hc _ ih => exact .gate hf hg (hc.trans hb) ih

theorem actual_computes_some_cap {V : Space ℝ} {p : ℝ[X]} {n : ℕ}
    (h : Computes V n p) : ∃ b, Capped b V n p := by
  induction h with
  | finish hp => exact ⟨0,.finish hp⟩
  | @gate V n p f g hf hg _ ih =>
    obtain ⟨b,hb⟩ := ih
    exact ⟨max b (f*g).natDegree,.gate hf hg (le_max_right _ _) (flag_capped_raise hb (le_max_left _ _))⟩

theorem actual_independent_flag_chart (y : Fin 45→ℝ) (hi : AlgebraicIndependent ℚ y)
    (hy : y∈AlgebraicBoundary.exactOutputs 7 44) : flag44HasChart y := by
  obtain ⟨_,Y,n,hn,hprog,hdeg,hcoeff⟩ := hy
  obtain ⟨b,hcap⟩ := actual_computes_some_cap hprog
  obtain ⟨k,hk,V,hist,hY⟩ := History.compress_ch6 hcap .start
  have hAI : AlgebraicIndependent ℚ (fun j : Fin (44+1)=>Y.coeff j.val) := by
    have he : y=(fun j : Fin (44+1)=>Y.coeff j.val) := funext hcoeff
    exact he ▸ hi
  have hk7 : k=7 := by
    by_contra hne
    have hle : k≤6 := by omega
    have hpow := Nat.pow_le_pow_left hle 2
    have hbound := (history_budget hist).upper hY hAI
    norm_num at hpow
    omega
  subst k
  obtain ⟨s,hs,_,_,he,_⟩ := actual_seven_independent_flag hist hY hdeg (by decide : 43≤44) hAI
  have hc := actual_flag_chart_of_trail hs he hY hdeg
  exact (funext hcoeff).symm ▸ hc

theorem actual_flag_chart_generic :
    ∃ q : MvPolynomial (Fin 45) ℚ, q ≠ 0 ∧ ∀ y : Fin 45 → ℝ,
      MvPolynomial.aeval y q ≠ 0 → y ∈ AlgebraicBoundary.exactOutputs 7 44 → flag44HasChart y :=
  flag44_rational_generic_chart actual_independent_flag_chart

#print axioms actual_flag_chart_of_trail
#print axioms actual_independent_flag_chart
#print axioms actual_flag_chart_generic
end
end MF25.SevenFlag
