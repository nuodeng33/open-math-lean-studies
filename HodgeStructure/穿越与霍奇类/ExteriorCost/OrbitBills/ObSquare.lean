import ObIncidence

namespace FullRows
open Finset
abbrev Dim (a : ℕ) := Fin (a+1)
abbrev Word (a : ℕ) := (Dim a → ℤ) × (Dim a → ℤ) × ℤ
abbrev Slots (a : ℕ) := Option (Dim a ⊕ Dim a)
abbrev Tab (a : ℕ) := Dim a → Dim a → ℤ
variable {a : ℕ} (P : Tab a)

structure Square (h : ℤ) : Prop where
  nonneg : ∀ i j, 0 ≤ P i j
  col : ∀ j, ∑ i, P i j = 2*h
  matchval : ∀ j l, ∑ i, P i j * P i l = h + if j=l then h else 0

def corners {k : ℕ} (e : Dim a ≃ Mark k) : Tab a :=
  fun i j => incident (e i).val (e j).val

theorem rows {k h : ℕ} (e : Dim a ≃ Mark k) (hk : 2^k = 4*h) :
    Square (corners e) h := by
  constructor
  · intro i j; unfold corners incident; split <;> decide
  · intro j
    rw [← col_weight h hk (e j)]
    exact e.sum_comp (fun i => incident i.val (e j).val)
  · intro j l
    have q := gram hk (e j) (e l)
    simp only [e.injective.eq_iff] at q
    rw [← q]
    exact e.sum_comp (fun i => incident i.val (e j).val * incident i.val (e l).val)

def mass (x : Dim a → ℤ) := ∑ i : Fin a, x i.castSucc
def front (x : Dim a → ℤ) (i : Dim a) := ∑ l : Fin a, P i l.succ * x l.castSucc
def back (y : Dim a → ℤ) (j : Dim a) := ∑ i, P i j * y i

def step (x : Dim a → ℤ) := Fin.cases (motive := fun _ => ℤ) 0 (fun i => x i.succ)

variable {h : ℤ} (hp : Square P h)
include hp

theorem total_front (x : Dim a → ℤ) :
    ∑ i, front P x i = 2*h * mass x := by
  unfold front mass
  rw [sum_comm,mul_sum]
  exact sum_congr rfl fun i _ => by rw [← sum_mul,hp.col]

theorem combined (x : Dim a → ℤ) (j : Dim a) :
    back P (fun i => -front P x i) j =
      -(h * mass x + h * Fin.cases (motive := fun _ => ℤ) 0 (fun i => x i.castSucc) j) := by
  simp only [back,front,mul_neg,sum_neg_distrib,mul_sum,← mul_assoc]
  congr 1
  rw [sum_comm]
  have f (k : Fin a) : ∑ i, P i j * P i k.succ * x k.castSucc =
      h * x k.castSucc + if j=k.succ then h*x k.castSucc else 0 := by
    rw [← sum_mul,hp.matchval,add_mul,ite_mul,zero_mul]
  rw [sum_congr rfl (fun i _ => f i),sum_add_distrib,← mul_sum]
  unfold mass
  induction j using Fin.cases with
  | zero => simp [Ne.symm (Fin.succ_ne_zero _)]
  | succ j => simp

end FullRows
