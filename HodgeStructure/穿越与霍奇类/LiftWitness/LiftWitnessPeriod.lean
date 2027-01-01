import LiftWitnessDegrees

namespace LiftWitness

variable {R : Type*} [AddCommGroup R]

/-- Each successive subtraction of the weight drops the filtration. -/
inductive Tail (T : R →+ R) : List ℕ → R → Prop
  | stop : Tail T [] 0
  | more (a : ℕ) (l : List ℕ) (x : R) (big : 2 < a)
      (down : Tail T l (T x - a • x)) : Tail T (a::l) x

theorem step_congr (T : R →+ R) (x : R) (a n : ℕ) :
    seqAt T (T x - a • x) n = T (seqAt T x n) - a • seqAt T x n := by
  induction n with
  | zero => rfl
  | succ n ih => rw [seq_step,ih,map_sub,map_nsmul,seq_step]

theorem no_repeat (T : R →+ R)
    (reg : ∀ v : R, ∀ l : ℕ, 0 < l → l • v = 0 → v = 0)
    {l : List ℕ} {x : R} (h : Tail T l x)
    (i j : ℕ) (hij : i < j) (he : seqAt T x i = seqAt T x j) : x = 0 := by
  induction h with
  | stop => rfl
  | more a l x big _ ih =>
    have ht : T x = a • x := by
      apply sub_eq_zero.mp
      apply ih
      rw [step_congr,step_congr,he]
    rw [raw_iter _ _ _ ht,raw_iter _ _ _ ht] at he
    exact distinct_scale x (a^i) (a^j)
      (Nat.pow_lt_pow_right (by omega) hij) reg he

theorem no_low (T : R →+ R)
    (reg : ∀ v : R, ∀ l : ℕ, 0 < l → l • v = 0 → v = 0)
    {l : List ℕ} {x : R} (h : Tail T l x) (he : T x = (2:ℕ) • x) : x = 0 := by
  induction h with
  | stop => rfl
  | more a l x big _ ih =>
    have ht : T x = a • x := by
      apply sub_eq_zero.mp
      apply ih
      rw [map_sub,he,map_nsmul,map_nsmul,smul_sub,he,smul_comm a]
    exact distinct_scale x 2 a big reg (he.symm.trans ht)

end LiftWitness
