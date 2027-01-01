import LbTransfer
import Mathlib.Data.Fintype.Card
import Mathlib.Data.Fintype.Fin

namespace LabelBudget
open Finset
variable {m : ℕ}

def orthogonal (C : Set (Finset (Fin m))) (x : Finset (Fin m)) : Prop :=
  ∀ c ∈ C, #(x ∩ c) % 2 = 0

def total (s : ℕ) (w : ℕ → Finset (Fin m)) := ∑ i ∈ range s, #(w i)

def signRealizes (C : Set (Finset (Fin m))) (s r p : ℕ) : Prop :=
  ∃ (w : ℕ → Finset (Fin m)) (u : ℕ → ℕ) (q : ℕ),
    (∀ i ∈ range s, orthogonal C (w i)) ∧ total s w = r+2*q ∧
    (∑ i ∈ range s, u i = p) ∧
      ∀ i ∈ range s, #(w i) ≤ u i ∧ u i + #(w i) ≤ 2*m

theorem total_bound (s : ℕ) (w : ℕ → Finset (Fin m)) :
    total s w ≤ s*m := by
  have le : ∀ i ∈ range s, #(w i) ≤ m :=
    fun i _ => by simpa using card_le_univ (w i)
  simpa only [total,sum_const,card_range,nsmul_eq_mul,Nat.cast_id]
    using sum_le_sum le

variable {s r p : ℕ} {C : Set (Finset (Fin m))}

theorem sign_window (hr : r%2 = 1) :
    signRealizes C s r p ↔
      ∃ w : ℕ → Finset (Fin m), (∀ i ∈ range s, orthogonal C (w i)) ∧
         total s w % 2 = 1 ∧ r ≤ total s w ∧
         total s w ≤ p ∧ p + total s w ≤ 2*m*s := by
  constructor
  · rintro ⟨w,u,q,c,h,b,hp⟩
    have h2 : total s w ≤ ∑ i ∈ range s, u i :=
      sum_le_sum fun i hi => (hp i hi).1
    have h3 : ∑ i ∈ range s, (u i + #(w i)) ≤ ∑ _ ∈ range s, 2*m :=
      sum_le_sum fun i hi => (hp i hi).2
    rw [sum_add_distrib,sum_const,card_range,nsmul_eq_mul] at h3
    simp only [Nat.cast_id,Nat.mul_comm s] at h3
    rw [← total] at h3
    exact ⟨w,c,by omega,by omega,by omega,by omega⟩
  · rintro ⟨w,c,h,a,l,b⟩
    have le : ∀ i ∈ range s, #(w i) + #(w i) ≤ 2*m := by
      intro i _
      have li : #(w i) ≤ m := by simpa using card_le_univ (w i)
      omega
    obtain ⟨u,hu,hu'⟩ := fill (fun i => #(w i)) (2*m) s p le l b
    exact ⟨w,u,(total s w-r)/2,c,by omega,hu,hu'⟩

theorem all_even {w : ℕ → Finset (Fin m)} (hc : ∀ x, orthogonal C x → #x%2=0)
    (hs : ∀ i ∈ range s, orthogonal C (w i)) : total s w%2=0 := by
  induction s with
  | zero => simp [total]
  | succ s ih =>
    have h := ih (fun i hi => hs i (mem_range.mpr (Nat.lt_succ_of_lt (mem_range.mp hi))))
    have h' := hc _ (hs s (mem_range.mpr (by omega)))
    rw [total,sum_range_succ]
    unfold total at h
    omega

theorem first_sign (hr : r%2=1) :
    signRealizes C r r (m*r) ↔
    ∃ x, orthogonal C x ∧ #x%2=1 := by
  rw [sign_window hr]
  constructor
  · rintro ⟨w,hw,h,-⟩
    by_contra! h0
    have e := all_even (fun x hx => by specialize h0 x hx; omega) hw
    omega
  · rintro ⟨x,hx,ho⟩
    let w : ℕ → Finset (Fin m) := fun _ => x
    have a : total r w = r*#x := by simp [total,w]
    have b := total_bound r w
    rw [Nat.mul_comm r m] at b
    have d : total r w%2 = 1 := by rw [a,Nat.mul_mod,hr,ho]
    have e : r ≤ total r w := by
      rw [a]
      exact Nat.le_mul_of_pos_right _ (by omega)
    rw [Nat.mul_assoc]
    exact ⟨w,fun _ _ => hx,d,e,b,by omega⟩

theorem full_sign (hc : univ ∈ C) (hr : r%2=1) :
    ¬signRealizes C s r p := by
  rw [sign_window hr]
  rintro ⟨w,hw,h,-⟩
  have h' := all_even (fun x hx => by simpa using hx univ hc) hw
  omega

end LabelBudget
