module

public import LogRank.ResilientRank

/-! One side of the surviving block admits a full rank-size test even if the splits depend on the entire previous transcript. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Resilient

open Finset Matrix LogRankConjecture Evasive
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

variable {s u v g N : ℕ} {F : Fin m → Fin m → Bool}

theorem remains {a i : ℕ} (hs : 0 < s) (hr : r < 2*s) (hi : i ≤ t)
    (h : 2^t*(s-1) < 2^i*a) :
    s ≤ a ∧ (i < t → r ≤ a) := by
  constructor
  · have hh := (Nat.mul_le_mul_right (s-1)
      (Nat.pow_le_pow_right (by decide : 0 < 2) hi)).trans_lt h
    have := Nat.lt_of_mul_lt_mul_left hh
    omega
  intro hl
  have hh := (Nat.mul_le_mul_right (s-1)
    (Nat.pow_le_pow_right (by decide : 0 < 2) (show i+1 ≤ t from hl))).trans_lt h
  rw [pow_succ,mul_assoc] at hh
  have := Nat.lt_of_mul_lt_mul_left hh
  omega

theorem shape {i j a b : ℕ} (hs : 0 < s) (hr : r < 2*s) (hij : i+j = t)
    (ha : u ≤ 2^i*a) (hb : v ≤ 2^j*b)
    (hx : 2^t*(s-1) < u) (hy : 2^t*(s-1) < v)
    (hz : t=0 → r ≤ u ∨ r ≤ v) :
    (s ≤ a ∧ r ≤ b) ∨ (r ≤ a ∧ s ≤ b) := by
  obtain ⟨h₁,h₂⟩ := remains (t := t) (i := i) (a := a) hs hr (by omega) (hx.trans_le ha)
  obtain ⟨h₃,h₄⟩ := remains (t := t) (i := j) (a := b) hs hr (by omega) (hy.trans_le hb)
  by_cases ht : t=0
  · rw [show i=0 by omega,pow_zero,one_mul] at ha
    rw [show j=0 by omega,pow_zero,one_mul] at hb
    have := hz ht
    omega
  omega

end LogRank.Resilient
