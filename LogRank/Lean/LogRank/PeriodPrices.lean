module

public import LogRank.PeriodTrichotomy

/-! A uniform index charge polynomial in the input costs, even after previous restrictions. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Periods

open Finset Matrix Compression Moment
open scoped Classical
variable {X Y : Type} {n k p q t : ℕ}

open Module
variable {G I : Type} [AddCommGroup G] [Fintype G] [Fintype I] {χ : I → G → ℝ}
  {h c m L d b s e r : ℕ} {f : X → G → Bool} {A : Finset X} {B S : Finset G}

def fuel (L c : ℕ) := 16*L*(loss L c+1)

def indexBits (L c : ℕ) :=
  2*(1+fuel L c*sampleSize (2*need L c (fuel L c)))

def stepBits (L c : ℕ) := loss L c + indexBits L c

def blockBits (L c : ℕ) := fuel L c * stepBits L c + 2

theorem index_bound (L c : ℕ) (hn : n ≤ fuel L c) :
    2*(1+n*sampleSize (2^height (need L c (fuel L c)))) ≤ indexBits L c := by
  have hp : 0 < need L c (fuel L c) := by unfold need; omega
  have hd : 2^height (need L c (fuel L c)) ≤ 2 * need L c (fuel L c) := by
    rw [height,pow_succ']
    exact Nat.mul_le_mul_left _ (Nat.pow_log_le_self 2 hp.ne')
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_left
    (Nat.mul_le_mul hn (Nat.pow_le_pow_left (Nat.mul_le_mul_left _
      (Nat.pow_le_pow_left hd _)) _)) 1)

theorem step [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : A.Nonempty) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hf : Fast f c) (hr : size f A B < 2^L) (hp : 0 < L) (hs : n ≤ fuel L c) :
    Block f A B 2 ∨ Drop f A B (loss L c) ∨ Gain B (indexBits L c) := by
  rcases alternatives hG hχ ha hb hn hf hr (loss_bound hp hr c) le_rfl (enough hr hs c)
    with hu|hu|⟨H,x,hk,hh⟩
  · exact Or.inl hu
  · exact Or.inr (Or.inl hu)
  exact Or.inr (Or.inr ⟨H,x,hk.trans (Nat.mul_le_mul_right _
    (Nat.pow_le_pow_right (by decide) (index_bound L c hs))),hh⟩)

theorem iterations (hr : r < 2^L) : r*15^(16*L) < 16^(16*L) := by
  rw [pow_mul,pow_mul]
  apply (Nat.mul_lt_mul_of_pos_right hr (by positivity : 0 < (15^16)^L)).trans_le
  rw [← mul_pow]
  exact Nat.pow_le_pow_left (by decide) _

theorem progress (h : r*15^(k+1) < 16^(k+1)) (hd : 16*s ≤ 15*r) :
    s*15^k < 16^k := by
  apply Nat.lt_of_mul_lt_mul_left (a := 16)
  rw [← mul_assoc,← pow_succ']
  apply (Nat.mul_le_mul_right _ hd).trans_lt
  rwa [mul_comm 15 r,mul_assoc,← pow_succ']

end LogRank.Periods
