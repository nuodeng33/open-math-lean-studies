module

public import RankCompetition.TR05.JetTerminalCycle
import Mathlib.Tactic.Linarith
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
The dimension charged to each of the three receivers, and independent
assignment of data to the three positions of the cycle.
-/

@[expose] public section
set_option autoImplicit false
open Finset

namespace RankCompetition.TR05.Jet.Terminal.Cycle

variable {I : Type} {a b r : ℕ}

def bill (D : Cycle I) (a b : ℕ) (i : I) :=
  let s := D.n (D.f i)
  let j := D.n (D.last i)
  let N := D.n i
  let u := D.excess a i
  let v := D.excess a (D.f i)
  (a*b-(a-j)*(b-j)) + (if v=0 then s+(s-1)^2 else (a-j)*s) +
    (if u=0 then N else N*u+1)

/-- Both ways of filling the primary and terminal rows cost N²+1 in total. -/
theorem incoming {N k u : ℕ} (hn : 0 < N) (he : k+u = N) :
    (if u=0 then N+(N-1)^2 else k*N) + (if u=0 then N else N*u+1) = N^2+1 := by
  by_cases hu : u = 0
  · rw [ite_eq_left hu,ite_eq_left hu]
    have h : N-1+1 = N := by omega
    nlinarith only [h,congrArg (fun t : ℕ => t*t) h]
  rw [ite_eq_right hu,ite_eq_right hu]
  nlinarith only [congrArg (fun t : ℕ => t*N) he]

theorem with_axes {N : ℕ} (ha : N ≤ a) (hb : N ≤ b) :
    a*b-(a-N)*(b-N) + (N^2+1) = N*(a+b)+1 := by
  have h : (a-N)*(b-N) ≤ a*b := Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ := congrArg (fun v => v*(b-N)) (Nat.add_sub_of_le ha)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le hb)
  have h₃ := congrArg (fun v => N*v) (Nat.add_sub_of_le hb)
  nlinarith only [h₁,h₂,h₃,Nat.sub_add_cancel h]

theorem Valid.total [Fintype I] {D : Cycle I} (H : D.Valid a b r) (hab : a ≤ b) :
    ∑ i, D.bill a b i = r*(a+b)+Fintype.card I := by
  let own (i : I) := a*b-(a-D.n i)*(b-D.n i)
  let first (i : I) := if D.excess a i = 0 then D.n i+(D.n i-1)^2 else
    (a-D.n (D.f i))*D.n i
  let lastCost (i : I) := if D.excess a i = 0 then D.n i else D.n i*D.excess a i+1
  have h₀ : (∑ i, own (D.last i)) = ∑ i, own i := Equiv.sum_comp (D.f.trans D.f) own
  have h₁ : (∑ i, first (D.f i)) = ∑ i, first i := Equiv.sum_comp D.f first
  have hp (i : I) : own i + first i + lastCost i = D.n i*(a+b)+1 := by
    have hn := (H.small i).le
    have he : a-D.n (D.f i)+D.excess a i = D.n i := by
      have := H.lower i
      unfold excess
      omega
    rw [Nat.add_assoc]
    exact (congrArg (own i + ·) (incoming (H.pos i) he)).trans (with_axes hn (hn.trans hab))
  change (∑ i, (own (D.last i) + first (D.f i) + lastCost i)) = _
  rw [sum_add_distrib,sum_add_distrib,h₀,h₁,← sum_add_distrib,← sum_add_distrib]
  simp_rw [hp]
  rw [sum_add_distrib,← sum_mul,H.count,sum_const,card_univ]
  simp

theorem Valid.assign {X : Type} [Fintype I] {D : Cycle I} (H : D.Valid a b r)
    (i : I) (x y z : X) :
    ∃ f : I → X, f i=x ∧ f (D.f i)=y ∧ f (D.last i)=z := by
  classical
  have h : D.last i ≠ D.f i := D.distinct (D.f i)
  refine ⟨fun t => if t=i then x else if t=D.f i then y else z,?_⟩
  simp [D.distinct i,H.skip i,h]

end RankCompetition.TR05.Jet.Terminal.Cycle
