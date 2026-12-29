module

public import RankCompetition.TR05.JetTerminalFlexFourDigits

/-!
The same price inequalities cover all four rows. Only one possible terminal
width is smaller than k, and then d=1, e=0 and the residual is exactly t.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

namespace Scale

variable (S : Scale B C r)

theorem payment (hN : n ≤ k+(S.t+1)) (hM : m ≤ k+(S.t+S.d))
    (he : n+m = B+u) (hu : S.t ≤ u) (hu' : u ≤ S.t+S.d)
    (hk : S.k ≤ k ∨ (S.k=k+1 ∧ u=S.t ∧ S.e=0 ∧ S.d=1)) :
    fee n u + m ≤ k*(u+2+S.l) := by
  have hw := S.wide
  have hl := S.pos
  by_cases hz : u = 0
  · rw [fee, ite_eq_left hz, hz, show k*(0+2+S.l) = 2*k+k*S.l by ring]
    have := S.middle
    have := S.parity
    rcases hk with h|⟨h,h',h'',hd⟩
    · have := Nat.mul_pos (by omega : 0 < k) hl
      omega
    · have hm : 2 ≤ k*S.l := by
        by_cases h₁ : 2 ≤ k
        · exact Nat.mul_le_mul h₁ (show 1 ≤ S.l from hl)
        have hk₁ : k=1 := by omega
        have := S.except
        have := S.size
        have := S.last
        rw [hk₁,one_mul]
        omega
      omega
  rw [fee, ite_eq_right hz]
  have hpay : u*(S.t+1)+(S.t+S.d)+1 ≤ k*(S.l+1) := by
    rcases hk with h|⟨h,h',he',hd⟩
    · have := Nat.mul_le_mul_right (S.t+1) hu'
      have := Nat.mul_le_mul_right (S.l+1) h
      have := S.high
      omega
    · have ht := S.low hd he'
      rw [show S.k-1=k by omega] at ht
      rw [h']
      exact ht
  nlinarith only [hpay,Nat.mul_le_mul_right u hN,hM]

theorem inequalities (i : Fin 4) :
    let n := S.sizeAt i
    let m := S.sizeAt (primary i)
    let k := B-S.sizeAt (endAt i)
    let u := n+m-B
    n+m = B+u ∧ k ≤ m ∧ u < k ∧ k ≤ n-u+1 ∧ n ≤ m+1 ∧
      fee n u + m ≤ k*(u+2+S.l) := by
  have h := digital S.word i
  have h₁ := (digital S.word (primary i)).1
  have h₂ := (digital S.word (endAt i)).1
  have hv : S.word.val = 2*S.e+S.d := rfl
  have := S.parity
  have := S.digit
  have := S.wide
  have := S.middle
  dsimp only [sizeAt]
  refine ⟨by omega,by omega,by omega,by omega,by omega,?_⟩
  apply S.payment <;> omega

end Scale

end Four

end RankCompetition.TR05.Jet.Terminal
