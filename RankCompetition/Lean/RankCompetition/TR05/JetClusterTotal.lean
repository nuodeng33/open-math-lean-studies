module

public import RankCompetition.TR05.JetClusterData

/-!
Adding the grid dimensions over all rows. The interactions within a source
account for the difference between its squared size and the block squares.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Finset
open scoped Classical

namespace RankCompetition.TR05.Jet.Cluster.Plan

variable {I T : Type} [Fintype T] {a b r : ℕ}

def weight (D : Plan I T) (a b r : ℕ) (i : I) : ℕ :=
  a*b-(a-D.size i)*(b-D.size i) + (r-D.size i) + D.forward i + D.inward i

variable {D : Plan I T}

theorem Ready.bounded (h : D.Ready a b r) (i : I) : D.weight a b r i ≤ a*b := by
  have h₀ : (a-D.size i)*(b-D.size i) ≤ a*b :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ := h.space i
  unfold weight
  omega

private theorem row_total (h : D.Ready a b r) (ha : 2 ≤ a) (hab : a ≤ b) (i : I) :
    D.weight a b r i + D.size i ^ 2 =
      D.size i * (a+b-3) + r + D.size i + D.size i + D.forward i + D.inward i := by
  have hn := h.fit i
  have hl : D.size i ≤ r := by
    rw [← h.total,size]
    exact sum_le_univ_sum_of_nonneg (fun _ => Nat.zero_le _)
  have h₀ : (a-D.size i)*(b-D.size i) ≤ a*b :=
    Nat.mul_le_mul (Nat.sub_le _ _) (Nat.sub_le _ _)
  have h₁ := congrArg (fun v => v*(b-D.size i)) (Nat.add_sub_of_le hn)
  have h₂ := congrArg (fun v => a*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₃ := congrArg (fun v => D.size i*v) (Nat.add_sub_of_le (hn.trans hab))
  have h₄ := congrArg (fun v => D.size i*v) (show a+b-3+3 = a+b by omega)
  unfold weight
  nlinarith only [h₁,h₂,h₃,h₄,Nat.sub_add_cancel h₀,Nat.sub_add_cancel hl]

variable [Fintype I]

private theorem rows_sum (f : T → I) (g : T → ℕ) :
    (∑ i, ∑ t ∈ univ.filter (fun t => f t=i), g t) = ∑ t, g t := by
  simp only [sum_filter]
  rw [sum_comm]
  simp

private theorem forward_sum (D : Plan I T) :
    (∑ i, D.forward i) + (∑ t, D.n t ^ 2) = ∑ i, D.size i ^ 2 := by
  have he (i : I) : D.prior (D.f i) = D.size i := by
    simp [prior,size,first,own]
  have hw (i : I) : D.forward i + (∑ t ∈ D.first i, D.n t ^ 2) = D.prior i ^ 2 := by
    rw [forward,← sum_add_distrib,sq]
    conv_rhs =>
      rhs
      rw [prior]
    rw [mul_sum]
    refine sum_congr rfl fun t ht => ?_
    have ht' : D.n t ≤ D.prior i :=
      single_le_sum (f:=D.n) (fun _ _ => Nat.zero_le _) ht
    rw [sq,← add_mul,Nat.sub_add_cancel ht']
  have hp : (∑ i, D.prior i ^ 2) = ∑ i, D.size i ^ 2 := by
    rw [← Equiv.sum_comp D.f (fun i => D.prior i ^ 2)]
    simp only [he]
  rw [← hp,← rows_sum (fun t => D.f (D.src t)) (fun t => D.n t ^ 2),← sum_add_distrib]
  exact sum_congr rfl fun i _ => hw i

private theorem inward_sum (h : D.Ready a b r) :
    (∑ i, D.inward i) + r + r = (∑ t, D.n t ^ 2) + Fintype.card T := by
  have he (i : I) :
      D.inward i = ∑ t ∈ univ.filter (fun t => D.finalRow t=i), (D.n t-1)^2 := by
    simp only [inward,last,sum_filter]
    refine sum_congr rfl fun t _ => ?_
    by_cases ht : 1 < D.n t
    · simp [ht]
    simp [ht,show D.n t-1=0 by omega]
  have hw (t : T) : (D.n t-1)^2 + D.n t + D.n t = D.n t ^ 2 + 1 := by
    obtain ⟨q,hq⟩ : ∃ q, D.n t=q+1 := ⟨D.n t-1,by have := h.pos t;omega⟩
    rw [hq,Nat.add_sub_cancel]
    ring
  have h' := sum_congr (s₁:=univ) rfl fun t _ => hw t
  simp only [sum_add_distrib,h.total,sum_const,card_univ,smul_eq_mul,mul_one] at h'
  simp only [he,rows_sum]
  exact h'

theorem Ready.total_weight (h : D.Ready a b r) (ha : 2 ≤ a) (hab : a ≤ b) :
    (∑ i, D.weight a b r i) = r*(Fintype.card I + (a+b-3)) + Fintype.card T := by
  have hs : (∑ i, D.size i) = r := (rows_sum D.src D.n).trans h.total
  have he := sum_congr (s₁:=univ) rfl fun i _ => row_total h ha hab i
  simp only [sum_add_distrib,← sum_mul,hs,sum_const,card_univ,smul_eq_mul] at he
  have h₁ := forward_sum D
  have h₂ := inward_sum h
  rw [mul_add,mul_comm r (Fintype.card I)]
  omega

end RankCompetition.TR05.Jet.Cluster.Plan
