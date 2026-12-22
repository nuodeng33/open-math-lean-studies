module

public import ShiftProfiles.Ceiling

@[expose] public section
namespace MultiplicationBudget.ShiftProfiles
open Polynomial CutRanks Variations
noncomputable section

namespace Slots

variable {s c : ℕ → ℕ} {a t i j l J : ℕ} {d : ℝ}

def potential (s : ℕ → ℕ) (a i l J : ℕ) (z : ℝ) :=
  ∑ j ∈ Finset.range J, (l:ℝ)*((load s a i j:ℝ)-z)^2

lemma potential_start (s : ℕ → ℕ) (a l J : ℕ) (z : ℝ) :
    potential s a a l J z = (J:ℝ)*l*z^2 := by
  have empty (j : ℕ) : load s a a j = 0 := by
    apply Finset.card_eq_zero.mpr
    apply Finset.eq_empty_of_forall_notMem
    intro i hi
    obtain ⟨lt,le,_⟩ := Finset.mem_filter.mp hi
    exact le.not_gt (Finset.mem_range.mp lt)
  simp only [potential,empty,Nat.cast_zero,zero_sub,neg_sq,Finset.sum_const,
    Finset.card_range,nsmul_eq_mul,mul_assoc]

lemma potential_step (ai : a ≤ i) (fit : s i < J) (l : ℕ) (z : ℝ) :
    potential s a (i+1) l J z - potential s a i l J z =
      (l:ℝ)*(2*load s a i (s i)+1-2*z) := by
  rw [potential,potential,←Finset.sum_sub_distrib,Finset.sum_eq_single_of_mem (s i)
    (Finset.mem_range.mpr fit)]
  · rw [next,ite_eq_left (And.intro ai rfl),Nat.cast_add,Nat.cast_one]
    ring
  intro j _ ne
  rw [next,ite_eq_right (fun he => ne he.2.symm),Nat.add_zero,sub_self]

lemma balance (h : Assigned s c a l d t) (cap : Capped s a t J) (ai : a ≤ i) (it : i ≤ t)
    (z : ℝ) : potential s a i l J z + (2*(l:ℝ)*z-2*d-l)*((i:ℝ)-a) ≤
      J*(l:ℝ)*z^2 + ∑ j ∈ Finset.range i, (c j:ℝ) := by
  induction i, ai using Nat.le_induction with
  | base =>
    rw [potential_start,sub_self,mul_zero,add_zero]
    exact le_add_of_nonneg_right (by positivity)
  | succ i ai ih =>
    have step := potential_step ai (cap i ai it) l z
    have cost := h.paid _ ai it
    have prev := ih (by omega)
    rw [Nat.cast_succ,Finset.sum_range_succ]
    linarith only [prev,step,cost]

theorem cost (h : Assigned s c a l d t) (cap : Capped s a t J) (at' : a ≤ t) (z : ℝ) :
    (2*(l:ℝ)*z-2*d-l)*((t:ℝ)-a) - J*(l:ℝ)*z^2 ≤
      ∑ j ∈ Finset.range t, (c j:ℝ) := by
  have le := balance h cap at' le_rfl z
  have nn : 0 ≤ potential s a t l J z := Finset.sum_nonneg fun _ _ => by positivity
  linarith only [le,nn]

end Slots

end
end MultiplicationBudget.ShiftProfiles
