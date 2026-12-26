import JetWords.Numeric
import Mathlib.Logic.Equiv.Fin.Basic
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.Order.BigOperators.Group.Finset
namespace JetWords

abbrev X (m : Layout) := Fin m.n
abbrev Y (m : Layout) := (X m × X m) ⊕ Fin m.k

def wideIndex (m : Layout) (i : X m) : ℕ := m.n * i.val

def entry (m : Layout) : Y m ≃ Fin m.size :=
  (Equiv.sumCongr finProdFinEquiv (Equiv.refl _)).trans finSumFinEquiv

def slot (m : Layout) (i : Y m) : ℕ := (entry m i).val

variable {m : Layout}

theorem inject_wide (hn : 0 < m.n) : Function.Injective (wideIndex m) :=
  fun _ _ h => Fin.ext (Nat.eq_of_mul_eq_mul_left hn h)

theorem inject_slot (m : Layout) : Function.Injective (slot m) :=
  fun _ _ h => (entry m).injective (Fin.ext h)

theorem slot_pair (i j : X m) : slot m (.inl (i,j)) = j.val + m.n * i.val := rfl
theorem slot_tail (i : Fin m.k) : slot m (.inr i) = m.n*m.n + i.val := rfl

theorem one_word (gap count : ℕ) (hg : 0 < gap) :
    ones gap count = stripe places (fun i : Fin count => gap * i.val) := by
  let d := places * gap
  have hd : 0 < d := Nat.mul_pos (by decide : 0 < places) hg
  have hr : 1 < (2:ℕ)^d := Nat.one_lt_pow hd.ne' (by decide)
  let a (k : ℕ) := ∑ i : Fin k, (2:ℕ)^(d*i.val)
  have eqn (k : ℕ) : a k * (2^d - 1) + 1 = (2:ℕ)^(d*k) := by
    induction k with
    | zero => simp [a]
    | succ k ih =>
      have hk : a (k+1) = a k + 2^(d*k) := by
        simp only [a, Fin.sum_univ_castSucc, Fin.val_castSucc, Fin.val_last]
      rw [hk,add_mul,Nat.mul_succ,pow_add]
      rw [Nat.mul_sub (2^(d*k)), Nat.mul_one]
      have h := Nat.le_mul_of_pos_right (2^(d*k)) (Nat.zero_lt_of_lt hr)
      omega
  have he : (2:ℕ)^(d*count) - 1 = a count * (2^d - 1) := by
    rw [← eqn]; omega
  change ((↑(((2:ℕ)^(d*count)-1) / (2^d-1))) : ℤ) = _
  rw [he,Nat.mul_div_cancel _ (Nat.sub_pos_of_lt hr)]
  simp [stripe,word,a,d,Nat.mul_assoc]

theorem short_eq (m : Layout) : m.short = stripe places (fun i : X m => i.val) := by
  simpa [Layout.short] using one_word 1 m.n (by decide)

theorem tall_eq (h : 0 < m.n) : m.tall = stripe places (wideIndex m) :=
  one_word m.n m.n h

theorem long_eq (m : Layout) : m.long = stripe places (slot m) := by
  rw [Layout.long,one_word 1 m.size (by decide)]
  simp only [one_mul,stripe,word,slot]
  exact ((entry m).sum_comp (fun i => (2:ℤ)^(places*i.val))).symm

theorem single_eq {ι : Type*} [Fintype ι] [DecidableEq ι]
    (e : ι → ℕ) (k : ι) (z : ℤ) :
    word places e (fun i => if i = k then z else 0) = z * singleton (e k) := by
  simp [word, singleton,Nat.shiftLeft_eq,ite_mul]

def outer (x y : X m → ℤ) : Y m → ℤ
  | .inl (i,j) => x i * y j
  | .inr _ => 0

theorem word_outer (x y : X m → ℤ) :
    word places (slot m) (outer x y) =
    word places (wideIndex m) x * word places Fin.val y := by
  unfold word
  rw [Fintype.sum_sum_type, Fintype.sum_prod_type, Finset.sum_mul]
  simp only [outer, zero_mul, Finset.sum_const_zero, add_zero, Finset.mul_sum, slot_pair]
  apply Finset.sum_congr rfl
  intro i _
  apply Finset.sum_congr rfl
  intro j _
  rw [mul_add, pow_add]
  unfold wideIndex
  ring

theorem cardY (m : Layout) : Fintype.card (Y m) = m.size :=
  (Fintype.card_congr (entry m)).trans (Fintype.card_fin _)

#print axioms one_word
#print axioms word_outer
end JetWords
