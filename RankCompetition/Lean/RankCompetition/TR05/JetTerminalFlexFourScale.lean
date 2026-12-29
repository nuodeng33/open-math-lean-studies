module

public import RankCompetition.TR05.JetTerminalFlexFourCost

/-!
Use r=2B+2t+d and B=2k+t+e, where d and e are digits.
The dimension condition becomes one lower bound on the width l.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Terminal

namespace Four

variable {B C r n k u p q m t d e l : ℕ}

structure Scale (B C r : ℕ) where
  k : ℕ
  t : ℕ
  e : ℕ
  d : ℕ
  l : ℕ
  middle : B = 2*k+t+e
  size : r = 2*B+2*t+d
  last : B+C = r+2+l
  digit : d ≤ 1
  parity : e ≤ 1
  wide : t+d+1 ≤ k
  pos : 0 < l
  budget : (2*t+d)*(2*t+d+4) ≤ (4*k+2*e-d)*l
  except : ¬(B=4 ∧ C=8)

theorem budget {Q : ℕ} (hr : r = 2*B+2*t+d) (hQ : Q+r = 4*B)
    (h : r*(B+C+2) ≤ 4*B*C) :
    Q*(r+2)+(2*t+d)*(2*t+d+4) ≤ Q*(B+C) := by
  have he : Q+2*t+d=2*B := by omega
  rw [hr] at h ⊢
  nlinarith only [h,congrArg (fun x => x*(B+2*t+d+2)) he,congrArg (·*C) he]

theorem scale (hb : 4 ≤ B) (hc : B+3 ≤ C) (he : ¬ (B=4 ∧ C=8))
    (hd : r*(B+C+2) ≤ 4*B*C) (hr : 2*B ≤ r) (hg : 3*r < 8*B-4) :
    Nonempty (Scale B C r) := by
  let t := (r-2*B)/2
  let d := (r-2*B)%2
  let k := (B-t)/2
  let e := (B-t)%2
  have hs : r=2*B+2*t+d := by unfold d t; omega
  have h₁ : d ≤ 1 := by unfold d; omega
  have h₂ : e ≤ 1 := by unfold e; omega
  have h₃ : B=2*k+t+e := by unfold e k; omega
  have hk : t+d+1 ≤ k := by omega
  let Q := 4*k+2*e-d
  have hQ : Q+r=4*B := by unfold Q; omega
  have hp : 0 < Q := by omega
  have ht := budget hs hQ hd
  have h₄ : r+2 ≤ B+C := Nat.le_of_mul_le_mul_left (by omega : Q*(r+2) ≤ Q*(B+C)) hp
  obtain ⟨l,hl⟩ := Nat.exists_eq_add_of_le h₄
  rw [hl,mul_add Q (r+2) l] at ht
  have hm : (2*t+d)*(2*t+d+4) ≤ Q*l := by omega
  refine ⟨⟨k,t,e,d,l,h₃,hs,hl,h₁,h₂,hk,?_,hm,he⟩⟩
  by_contra! h
  rw [show l=0 by omega,mul_zero] at hm
  have h₅ : 0 < 2*t+d := by omega
  have := Nat.mul_pos h₅ (by omega : 0 < 2*t+d+4)
  omega

namespace Scale

variable (S : Scale B C r)

theorem high :
    (S.t+S.d)*(S.t+1)+(S.t+S.d)+1 ≤ S.k*(S.l+1) := by
  have hw := S.wide
  rcases le_or_gt S.l S.t with h|h
  · have hh : 4*S.k+2*S.e-S.d+S.d = 4*S.k+2*S.e := by omega
    nlinarith only [S.budget,hw,h,congrArg (·*S.l) hh,Nat.mul_le_mul_right S.l S.parity,
      Nat.zero_le (S.d*S.l),Nat.zero_le (S.d*S.d),Nat.zero_le S.t]
  · nlinarith only [Nat.mul_le_mul hw (by omega : S.t+2 ≤ S.l+1),Nat.zero_le S.t]

theorem low (hd : S.d=1) (he : S.e=0) :
    S.t*(S.t+1)+(S.t+S.d)+1 ≤ (S.k-1)*(S.l+1) := by
  have hw := S.wide
  have hb := S.budget
  rw [hd,he] at hb
  rw [hd]
  have hk : S.t+1 ≤ S.k-1 := by omega
  rcases le_or_gt S.l S.t with h|h
  · have hh : 4*S.k+2*0-1 = 4*(S.k-1)+3 := by omega
    rw [hh] at hb
    nlinarith only [hb,h,hk,Nat.zero_le S.t]
  · nlinarith only [Nat.mul_le_mul hk (by omega : S.t+2 ≤ S.l+1),Nat.zero_le S.t]

end Scale

end Four

end RankCompetition.TR05.Jet.Terminal
