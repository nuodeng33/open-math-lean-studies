module

public import LogRank.ScoreSpan
import Mathlib.Algebra.BigOperators.Ring.Finset

/-!
One strategy may be chosen after seeing all coordinates of a tuple.
The rank of its matrix of product scores controls the cost of reverting
to one fixed coordinate and strategy.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Scores
open Finset

variable {X Z : Type} {n K D : ℕ}

def batch (w : Z → Fin n → X → ℝ) : Matrix Z (Fin n → X) ℝ :=
  Matrix.of fun z v => ∏ i, w z i (v i)

variable [Fintype X] [Fintype Z]

omit [Fintype Z] in
theorem batch_sum (w : Z → Fin n → X → ℝ) (z : Z) :
    ∑ v, |batch w z v| = ∏ i, ∑ x, |w z i x| := by
  simp only [batch,Matrix.of_apply,Finset.abs_prod]
  exact (Fintype.prod_sum (κ := fun _ : Fin n => X) (fun i x => |w z i x|)).symm

/-- A dense set of successes for possibly different strategies forces
one scalar score with significant total weight. -/
theorem one_coordinate [Nonempty X] (w : Z → Fin n → X → ℝ)
    (hn : 0 < n) (hk : 0 < K) (hd : 0 < D) (hr : (batch w).rank ≤ D^n)
    (S : Finset (Fin n → X)) (hs : Fintype.card X ^ n ≤ K^n * S.card)
    (hw : ∀ v ∈ S, ∃ z, (1/2:ℝ)^n ≤ |batch w z v|) :
    ∃ z i, (Fintype.card X:ℝ) ≤ 2*K*D * (∑ x, |w z i x|) := by
  classical
  have hsp : S.Nonempty := card_pos.mp (Nat.pos_of_mul_pos_left
    ((Nat.pow_pos Fintype.card_pos).trans_le hs))
  obtain ⟨v,hv⟩ := hsp
  obtain ⟨z₀,_⟩ := hw v hv
  let m (z : Z) (i : Fin n) := ∑ x, |w z i x|
  obtain ⟨⟨z,i⟩,_,hm⟩ := univ.exists_max_image (fun p : Z × Fin n => m p.1 p.2)
    ⟨(z₀,⟨0,hn⟩),mem_univ _⟩
  have hm' (z' i') : m z' i' ≤ m z i := hm (z',i') (mem_univ _)
  have hx : 0 ≤ m z i := sum_nonneg fun _ _ => abs_nonneg _
  have hrow (z' : Z) : ∑ v, |batch w z' v| ≤ m z i ^ n := by
    rw [batch_sum]
    apply (prod_le_prod₀ (fun _ _ => sum_nonneg fun _ _ => abs_nonneg _)
      (fun j _ => hm' z' j)).trans
    rw [prod_const,card_univ,Fintype.card_fin]
  have ht : S.card*(1/2:ℝ)^n ≤ (D:ℝ)^n*m z i ^ n :=
    (covered_sum _ S hw hrow).trans
      (mul_le_mul_of_nonneg_right (by exact_mod_cast hr) (pow_nonneg hx _))
  refine ⟨z,i,?_⟩
  change (Fintype.card X:ℝ) ≤ 2*K*D*m z i
  by_contra! hlt
  have hp := pow_lt_pow_left₀ hlt (by positivity) hn.ne'
  apply hp.not_ge
  calc
    _ ≤ (K:ℝ)^n * S.card := by exact_mod_cast hs
    _ = (2*K:ℝ)^n * (S.card*(1/2:ℝ)^n) := by
      rw [show (2*K:ℝ)^n * (S.card*(1/2:ℝ)^n) =
        ((2*K:ℝ)^n * (1/2:ℝ)^n) * S.card by ring,← mul_pow]
      ring
    _ ≤ (2*K:ℝ)^n * ((D:ℝ)^n*m z i ^ n) :=
      mul_le_mul_of_nonneg_left ht (by positivity)
    _ = _ := by rw [← mul_pow,← mul_pow]; ring

omit [Fintype Z] in
theorem localize (v : X → ℝ) (G : Finset X) (hk : 0 < K) (hd : 0 < D)
    (hv : ∀ x, |v x| ≤ 1)
    (hl : ∀ x, x ∉ G → |v x| ≤ 1/(4*K*D:ℝ))
    (h : (Fintype.card X:ℝ) ≤ 2*K*D * (∑ x, |v x|)) :
    Fintype.card X ≤ 4*K*D*G.card := by
  classical
  have hp : 0 < (4*K*D:ℝ) := by positivity
  have hm : ∑ x, |v x| ≤ (G.card:ℝ) + Fintype.card X * (1/(4*K*D:ℝ)) := by
    calc
      _ ≤ ∑ x, ((if x ∈ G then (1:ℝ) else 0) + 1/(4*K*D:ℝ)) := by
        refine sum_le_sum fun x _ => ?_
        split
        · exact (hv x).trans (le_add_of_nonneg_right (by positivity))
        · simpa only [zero_add] using hl x (by assumption)
      _ = _ := by rw [sum_add_distrib,Finset.sum_boole,sum_const,
        nsmul_eq_mul,card_univ,show univ.filter (· ∈ G) = G by ext; simp]
  have he := mul_le_mul_of_nonneg_left hm hp.le
  rw [mul_add,show (4*K*D:ℝ)*(Fintype.card X*(1/(4*K*D:ℝ))) = Fintype.card X by
    rw [mul_left_comm, mul_one_div_cancel hp.ne',mul_one]] at he
  have h' : (Fintype.card X:ℝ) ≤ 4*K*D*G.card := by linarith
  exact_mod_cast h'

/-- Errors are charged separately per coordinate. No tolerance decaying
exponentially in the batch length is required. -/
theorem extract [Nonempty X] (w : Z → Fin n → X → ℝ)
    (hn : 0 < n) (hk : 0 < K) (hd : 0 < D) (hr : (batch w).rank ≤ D^n)
    (S : Finset (Fin n → X)) (hs : Fintype.card X ^ n ≤ K^n * S.card)
    (hw : ∀ v ∈ S, ∃ z, (1/2:ℝ)^n ≤ |batch w z v|)
    (G : Z → Fin n → Finset X)
    (hv : ∀ z i x, |w z i x| ≤ 1)
    (hl : ∀ z i x, x ∉ G z i → |w z i x| ≤ 1/(4*K*D:ℝ)) :
    ∃ z i, Fintype.card X ≤ 4*K*D*(G z i).card := by
  obtain ⟨z,i,h⟩ := one_coordinate w hn hk hd hr S hs hw
  exact ⟨z,i,localize _ _ hk hd (hv z i) (hl z i) h⟩

end LogRank.Scores
