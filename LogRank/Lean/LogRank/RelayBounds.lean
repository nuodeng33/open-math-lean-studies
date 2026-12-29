module

public import LogRank.RelayDensity
public import LogRank.RelaySharp
public import LogRank.GraphExponent

/-! The rank is polynomial, lies below the completion threshold eventually, and the addressing surcharge is logarithmic. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}

open Spread

theorem bit_bound {u : ℕ → ℕ} (hg : Periods.Grows u) :
    ∃ c : ℕ, ∀ n : ℕ, 1 ≤ n → height (u n) ≤ c * height n := by
  obtain ⟨a,p,hp⟩ := hg
  refine ⟨height a+p+1,fun n hn => ?_⟩
  have hh : u n ≤ 2^(height a+p*height n) := by
    rw [pow_add,mul_comm p,pow_mul]
    exact (hp n hn).trans (Nat.mul_le_mul (lt_two_height a).le
      (Nat.pow_le_pow_left (lt_two_height n).le p))
  have hb := height_mono hh
  change _ ≤ Nat.log 2 (2^(height a+p*height n)) + 1 at hb
  rw [Nat.log_pow (by decide)] at hb
  rw [add_mul,add_mul,one_mul]
  have hi := height_pos n
  have hj := Nat.mul_le_mul_left (height a) hi
  rw [Nat.mul_one] at hj
  omega

theorem manageable :
    ∃ a p c N : ℕ, 0 < N ∧ ∀ n : ℕ, N ≤ n →
      cap n ≤ a*n^p ∧ a*n^p ≤ 2^n ∧ toll n + 3 ≤ c*height n := by
  obtain ⟨a,p,ha⟩ := grows_cap
  obtain ⟨N,hN,ht⟩ := FourTree.beats_polynomial (by decide : 0 < 1)
    (by decide : 1 < 2) a p
  have hg := Periods.grows_total Periods.input
  obtain ⟨b,hb⟩ := bit_bound (show Periods.Grows positions from
    (Periods.fixed 4194304).mul (hg.add (Periods.fixed 1)))
  obtain ⟨q,hq⟩ := bit_bound (show Periods.Grows arity from
    ((Periods.fixed 64).mul (hg.add (Periods.fixed 2))).add (Periods.fixed 1))
  refine ⟨a,p,b+q+6,N,hN,fun n hn => ⟨ha n (hN.trans_le hn),by simpa using ht n hn,?_⟩⟩
  have hu := hb n (hN.trans_le hn)
  have hv := hq n (hN.trans_le hn)
  have hw := height_succ n
  have hh := height_pos n
  rw [add_mul,add_mul]
  unfold toll
  omega

end LogRank.Relay
