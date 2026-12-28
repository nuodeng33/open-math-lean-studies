module

public import LogRank.ProjectionCost

/-! With m at most 2^h and at most h actual-column probes per
row-side answer, the simultaneous dimension cannot also be at most h
on the projection examples once the strength exceeds a cubic in h. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {U : X → Fin m → Bool} {V : Y → Fin m → Bool}
  {T S : Finset Y} {a : Y → Bool} {t : ℕ}

variable {q l : ℕ}

variable [Fintype X] [Fintype Y]

theorem power_test (hh : 2^t ≤ t*2^n) : t ≤ 2*n+2 := by
  have ht : t ≤ 2^(t/2+1) := by
    rw [pow_succ]
    have := Nat.lt_two_pow_self (n := t/2)
    omega
  have hv := hh.trans (Nat.mul_le_mul_right _ ht)
  rw [← pow_add] at hv
  by_contra! hu
  exact hv.not_gt (Nat.pow_lt_pow_right (by decide) (by omega))

theorem obstruction (hy : 2^t ≤ Fintype.card Y) (hs : Full f t) (hm : m ≤ 2^h)
    (hg : Guards f b (together f b U V)) (hp : Pins f U h)
    (hd : Dim (together f b U V) h) :
    t ≤ 2*(h+2)^3+2 := by
  by_cases ht : h*(height (m+1)*h+1)+2 ≤ t
  · have hu := power_test (hy.trans (column_bound hg hp hd hs ht))
    exact hu.trans (Nat.add_le_add_right (Nat.mul_le_mul_left _ (bound hm)) _)
  have hu := (height_succ m).trans (Nat.add_le_add_right (height_mono hm) 1)
  rw [show height (2^h) = h+1 by rw [height,Nat.log_pow (by decide)]] at hu
  have hx := Nat.mul_le_mul_left h (Nat.add_le_add_right (Nat.mul_le_mul_right h hu) 1)
  nlinarith only [ht,hx,Nat.zero_le h,Nat.zero_le (h^2),Nat.zero_le (h^3)]

def Restricted (f : X → Y → Bool) (b : Bool) (h : ℕ) :=
  ∃ m ≤ 2^h, ∃ (U : X → Fin m → Bool) (V : Y → Fin m → Bool),
    Guards f b (together f b U V) ∧ Pins f U h ∧ Dim (together f b U V) h

theorem examples_gap (t : ℕ) [NeZero t] :
    ∃ f : Row (count t) (rangeSize t) → Fin (2^t) → Bool,
      (bitMatrix f).rank ≤ count t * rangeSize t ∧ Computes f (cost t) ∧
      (∀ b, SmallFit f b (cost t+1)) ∧
      ∀ b h, Restricted f b h → t ≤ 2*(h+2)^3+2 := by
  obtain ⟨f,hf,hr,hc⟩ := examples t
  refine ⟨f,hr,hc,of_protocol hc,?_⟩
  rintro b h ⟨m,hm,U,V,hg,hp,hd⟩
  exact obstruction (Fintype.card_fin _).ge hf hm hg hp hd

end LogRank.Literals
