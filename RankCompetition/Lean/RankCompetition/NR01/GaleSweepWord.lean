module

public import RankCompetition.NR01.GaleSweepRoute

/-!
Appending alternating support masks does not change any earlier entry.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset
open scoped Classical
namespace RankCompetition.NR01.Gale.Sweep

open Bits

variable {E : Board} {L i j k l t r : ℕ} {X : ℕ → ℕ}

def put (q a m : ℕ) := q + (a <<< (9*m))

variable {q a m : ℕ}

theorem earlier (q a : ℕ) (h : i < m) : get 9 (put q a m) i = get 9 q i := by
  have he : 9*m = 9*i + (9*(m-i)) := by omega
  rw [Bits.get,Bits.get,put,Nat.shiftRight_eq_div_pow,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,he,
    pow_add,← mul_assoc,mul_right_comm a, Nat.add_mul_div_right _ _ (by positivity)]
  have hd : 2^9 ∣ (2:ℕ)^(9*(m-i)) := pow_dvd_pow 2 (by omega)
  rw [Nat.add_mod,Nat.mod_eq_zero_of_dvd (dvd_mul_of_dvd_right hd a),add_zero,Nat.mod_mod]

theorem current (hq : q < 2^(9*m)) (ha : a < 2^9) :
    get 9 (put q a m) m = a := by
  rw [Bits.get,put,Nat.shiftRight_eq_div_pow,Nat.shiftLeft_eq,
    Nat.add_mul_div_right _ _ (by positivity),Nat.div_eq_of_lt hq,zero_add,Nat.mod_eq_of_lt ha]

theorem length_put (hq : q < 2^(9*m)) (ha : a < 2^9) :
    put q a m < 2^(9*(m+1)) := by
  rw [put,Nat.shiftLeft_eq,Nat.mul_succ,pow_add,mul_comm (2^(9*m))]
  calc
    _ < (a+1)*2^(9*m) := by rw [add_mul,one_mul,add_comm]; exact Nat.add_lt_add_left hq _
    _ ≤ _ := Nat.mul_le_mul_right _ ha

structure Prefix (E : Board) (X : ℕ → ℕ) (t q : ℕ) : Prop where
  len : q < 2^(9*(2*t+1))
  xs : ∀ i ≤ t, get 9 q (2*i) = E.tile (X i)
  ys : ∀ i < t, get 9 q (2*i+1) = Flag.dualMask (E.tile (X i)) (E.tile (X (i+1)))

def record (E : Board) (q i j t : ℕ) : ℕ :=
  put (put q (Flag.dualMask (E.tile i) (E.tile j)) (2*t+1)) (E.tile j) (2*t+2)

theorem Prefix.start (H : Route E L X) : Prefix E X 0 (E.tile (X 0)) := by
  have hx := H.code (Nat.zero_le L)
  refine ⟨hx,?_,by intro i hi;omega⟩
  intro i hi
  rw [Nat.eq_zero_of_le_zero hi,mul_zero,get_zero,Nat.mod_eq_of_lt hx]

theorem Prefix.next (H : Route E L X) (ht : t < L) (hp : Prefix E X t q) :
    Prefix E X (t+1) (record E q (X t) (X (t+1)) t) := by
  have hh := length_put hp.len (H.face ht)
  refine ⟨by rw [show 2*(t+1)+1=2*t+2+1 by omega];exact length_put hh (H.code ht),?_,?_⟩
  · intro i hi
    unfold record
    rcases hi.eq_or_lt with h|h
    · rw [h,show 2*(t+1)=2*t+2 by omega]
      exact current hh (H.code ht)
    rw [earlier _ _ (by omega),earlier _ _ (by omega)]
    exact hp.xs _ (by omega)
  intro i hi
  unfold record
  rw [earlier _ _ (by omega)]
  rcases (show i ≤ t by omega).eq_or_lt with h|h
  · rw [h]
    exact current hp.len (H.face ht)
  rw [earlier _ _ (by omega)]
  exact hp.ys _ h

theorem Prefix.finish (H : Route E L X) (ht : t+1 = L) (hp : Prefix E X t q) :
    Written E L X (put q (Flag.dualMask (E.tile (X t)) (E.tile (X 0))) (2*t+1)) := by
  constructor
  · intro i hi
    rw [earlier _ _ (by omega)]
    exact hp.xs _ (by omega)
  intro i hi
  rcases (show i ≤ t by omega).eq_or_lt with h|h
  · rw [h,← show X (t+1) = X 0 by rw [ht,H.final]]
    exact current hp.len (H.face (by omega))
  rw [earlier _ _ (by omega)]
  exact hp.ys _ h

end RankCompetition.NR01.Gale.Sweep
