module

public import LogRank.CascadeHalve

/-! Two consecutive rank halvings decrease the costly part of the next step by a factor of two. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Cascade

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}
open Erasure Abundant
variable {s j a z N l p : ℕ} {f : X → Y → Bool}

def total (r p t j : ℕ) := 2*t*(p+4+height r)+200000*(2^j-1)+3

theorem accounting (r p t j : ℕ) : spend p j+height r+
    (spend p j+height r+total r p t (j-1)) = total r p (t+1) j := by
  cases j with
  | zero =>
    simp only [spend,extra,total,Nat.zero_sub,pow_zero,Nat.sub_self,mul_zero]
    ring
  | succ j =>
    have : 0 < 2^j := by positivity
    simp only [spend,extra,total,SparsePhase.areaCost,Nat.succ_sub_one,
      pow_succ 2 (j+1),pow_succ 2 j,Nat.mul_add 2 t 1]
    rw [add_mul]
    omega

theorem steps (a p r t j : ℕ) :
    Level a p r (min (4^t) (a*4^j)) (total r p t j) := by
  induction t generalizing j with
  | zero =>
    intro X Y _ _ f _ _ hn
    rw [pow_zero] at hn
    unfold total
    exact (computes_rank_succ f).weaken (by omega)
  | succ t ih =>
    let K := min (4^t) (a*4^(j-1))
    let N := min (4^(t+1)) (a*4^j)
    have h : N ≤ 4*K := by
      have he : a*4^j ≤ 4*(a*4^(j-1)) := by
        cases j with
        | zero => simp;omega
        | succ j => rw [Nat.succ_sub_one,pow_succ]; exact le_of_eq (by ring)
      unfold N K
      rw [pow_succ]
      omega
    have hn : N ≤ a*4^j := min_le_right ..
    have hh : Level a p r (min (2*K) (a*4^j)) (spend p j+height r+total r p t (j-1)) :=
      Level.halve (ih (j-1)) (by unfold total;omega) (min_le_left ..) (min_le_right ..)
    have hF : Level a p r N (spend p j+height r+
        (spend p j+height r+total r p t (j-1))) :=
      Level.halve (n := N) (j := j) (k := min (2*K) (a*4^j)) hh
        (by unfold total;omega) (by omega) hn
    rw [accounting] at hF
    exact @hF

end LogRank.Cascade
