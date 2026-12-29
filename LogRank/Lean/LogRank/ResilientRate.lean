module

public import LogRank.ResilientPivot

/-! For every rectangle with both sides at least the host rank, even a low-rank alteration needs almost twice the shorter length in binary depth capacity. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}
variable [Fintype X] [Fintype Y] {l : X ↪ Fin m} {e : Y ↪ Fin m} {G : X → Y → Bool}

theorem rate (h : Both F r g) (hr : (commMatrix F).rank = r)
    (hr' : 2 ≤ r) (hg : 8 ≤ g) (hd : Error F l e G d) (he : 2*(g*d) ≤ r)
    (hx : r ≤ Fintype.card X) (hy : r ≤ Fintype.card Y) :
    2*((g-4)*min (Fintype.card X) (Fintype.card Y)) < g*2^detCommComplexity G := by
  obtain ⟨s,hs,h₁,h₂,hl,hu⟩ := pivot hr' hg
  let b := anchor r g+1
  have hh : g*(d+(2^b+1)/2)+s+r ≤ g*s := by
    rw [show (2^b+1)/2 = 2^anchor r g by unfold b;rw [pow_succ];omega,mul_add]
    rw [Nat.sub_mul] at hu
    have := Nat.mul_le_mul_right s hg
    omega
  have hh' : b < detCommComplexity G := by
    have ht := lower (t := 0) h hr hd hs h₁ h₂
      (by rw [pow_zero,one_mul];omega) (by rw [pow_zero,one_mul];omega)
      (fun _ => Or.inl hx) hh
    rwa [zero_add] at ht
  let t := detCommComplexity G-b
  have hq : t+b = detCommComplexity G := Nat.sub_add_cancel hh'.le
  by_contra! hz
  rw [← hq,pow_add,show b = anchor r g+1 from rfl,pow_succ] at hz
  have ht : 2^t*(s-1) < min (Fintype.card X) (Fintype.card Y) := by
    apply Nat.lt_of_mul_lt_mul_left (a := 2*(g-4))
    rw [← mul_assoc 2 (g-4)] at hz
    apply lt_of_lt_of_le _ hz
    have hv := Nat.mul_lt_mul_of_pos_left hl (by positivity : 0 < 2*2^t)
    convert hv using 1 <;> ring
  exact (lower (t := t) h hr hd hs h₁ h₂ (lt_min_iff.mp ht).1
    (lt_min_iff.mp ht).2 (fun _ => Or.inl hx) hh).ne hq

end LogRank.Resilient
