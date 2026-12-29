module

public import LogRank.PeriodAction

/-! One step on a subtable with positive rank. Both an actual rank loss and a coset density gain are allowed. -/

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

theorem alternatives [Nonempty I] (hG : Spread.Binary G) (hχ : Signs χ)
    (ha : A.Nonempty) (hb : B.Nonempty) (hn : Fintype.card G ≤ 2^n * B.card)
    (hf : Fast f c) (hr : size f A B < 2^L) (hL : 2 * size f A B * 2^c ≤ 2^d)
    (hd : 32*L*power c ≤ d)
    (ht : 4096 * 2^(n+d) * size f A B ^ power c ≤ 2^(2*2^k)) :
    Block f A B 2 ∨ Drop f A B d ∨ Gain B (2*(1+n*sampleSize (2^k))) := by
  by_cases hnb : Block f A B 2
  · exact Or.inl hnb
  right
  by_cases hno : Drop f A B d
  · exact Or.inl hno
  right
  obtain ⟨a,hv,hv'⟩ := faithful (f := f) (A := A) (B := B) rfl
  obtain ⟨S,hs,hs',hc⟩ := prepare (v := coords f a) (positive_size f ha hb) hr
    (fun y _ i => column_unit f A y (a i)) hv (power c)
  have hl := hs'.trans (Nat.mul_le_mul_right _ (Nat.pow_le_pow_right (by decide) hd))
  rcases hc with hlow|⟨M,hu,hthin⟩
  · have := hv' S hs
    exact (hno ⟨A,Subset.rfl,S,hs,Nat.le_mul_of_pos_left _ (Nat.two_pow_pos _),hl,by omega⟩).elim
  exact test_gain hG hχ ha hb hn hL hno hnb hf hs hl ht a M hu hthin

def loss (L c : ℕ) := 32*L*power c

theorem loss_bound (hp : 0 < L) (hr : h < 2^L) (c : ℕ) :
    2*h*2^c ≤ 2^loss L c := by
  have he : 1+L+c ≤ loss L c := by
    unfold loss power
    nlinarith only [hp,Nat.mul_le_mul_right c hp]
  apply le_trans _ (Nat.pow_le_pow_right (by decide) he)
  rw [pow_add,pow_add,pow_one]
  exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hr.le)

def need (L c b : ℕ) := 12+(b+loss L c)+L*power c

theorem enough (hr : h < 2^L) (hn : n ≤ b) (c : ℕ) :
    4096 * 2^(n+loss L c) * h ^ power c ≤ 2^(2*2^height (need L c b)) := by
  have he : 12+(n+loss L c)+L*power c ≤ need L c b := by unfold need; omega
  apply le_trans _ (Nat.pow_le_pow_right (by decide)
    (he.trans ((lt_two_height _).le.trans (Nat.le_mul_of_pos_left _ (by decide : 0 < 2)))))
  rw [pow_add (2:ℕ) (12+_),pow_add (2:ℕ) 12,pow_mul]
  exact Nat.mul_le_mul_left _ (Nat.pow_le_pow_left hr.le _)

end LogRank.Periods
