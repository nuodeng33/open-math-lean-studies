import TraversalArithmetic.Dyadic
import Mathlib.Data.Fintype.EquivFin
import Mathlib.Tactic.Linarith

namespace TraversalArithmetic
open Finset

abbrev Modulus (k : ℕ) := 2^(k+2)

theorem modulus_eq (k : ℕ) : Modulus k = 2^k * 4 := by
  unfold Modulus
  rw [pow_add]
  rfl

theorem modulus_pos (k : ℕ) : 0 < Modulus k := pow_pos (by decide) _

def Column (k a t : ℕ) : Bit := ↑(a * 5^t / Modulus k : ℕ)

theorem column_remainder (k a t : ℕ) :
    Column k a t = Column k (a % Modulus k) t + ↑(a / Modulus k) := by
  have e : a * 5^t = (a % Modulus k)*5^t + Modulus k * ((a / Modulus k)*5^t) := by
    rw [← mul_assoc, ← add_mul, Nat.mod_add_div]
  unfold Column
  rw [e, Nat.add_mul_div_left _ _ (modulus_pos k)]
  simp only [Nat.cast_add, Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, five_odd, mul_one]

theorem column_five (k a t : ℕ) :
    FloorBits k (t+a) = Column k (5^a % Modulus k) t + ↑(5^a / Modulus k) := by
  rw [← column_remainder]
  unfold FloorBits Column
  rw [pow_add, mul_comm]

theorem shifts_distinct {k i j : ℕ} (hi : i < 2^k) (hj : j < 2^k)
    (b : Bit) (h : ∀ t, FloorBits k (t+i) + FloorBits k (t+j) = b) : i = j := by
  let c : ℕ → Bit := fun t => (if t=i then 1 else 0) + (if t=j then 1 else 0)
  have hc : ∀ t, ∑ x ∈ range (2^k), c x * FloorBits k (t+x) = b := by
    intro t
    simp only [c, add_mul, ite_mul, one_mul, zero_mul, sum_add_distrib, sum_ite_eq',
      mem_range, hi, hj, ite_true, h]
  have hz := powers_of_five k c b hc i hi
  by_contra ne
  simp [c,ne] at hz

theorem five_mod_four (i : ℕ) : 5^i % 4 = 1 := by
  rw [Nat.pow_mod, show 5%4=1 from rfl, one_pow]
  rfl

theorem five_modulus_mod_four (k i : ℕ) : (5^i % Modulus k)%4=1 := by
  rw [Nat.mod_mod_of_dvd _ (show 4 ∣ Modulus k by rw [modulus_eq]; exact dvd_mul_left _ _)]
  exact five_mod_four i

def index (k : ℕ) (i : Fin (2^k)) : Fin (2^k) :=
  ⟨5^i.val % Modulus k / 4, (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2 (by
    rw [← modulus_eq]
    exact Nat.mod_lt _ (modulus_pos k))⟩

theorem index_injective (k : ℕ) : Function.Injective (index k) := by
  intro i j eq
  have hz : 5^i.val % Modulus k / 4 = 5^j.val % Modulus k / 4 := congrArg Fin.val eq
  have he : 5^i.val % Modulus k = 5^j.val % Modulus k := by
    have hm := five_modulus_mod_four k i.val
    have hn := five_modulus_mod_four k j.val
    omega
  apply Fin.ext
  apply shifts_distinct i.isLt j.isLt
    ((↑(5^i.val / Modulus k) : Bit) + ↑(5^j.val / Modulus k))
  intro t
  rw [column_five, column_five, he, add_add_add_comm, bit_twice, zero_add]

theorem represents {k a : ℕ} (ha : a < Modulus k) (h : a % 4 = 1) :
    ∃ i < 2^k, 5^i % Modulus k = a := by
  let x : Fin (2^k) := ⟨a/4, (Nat.div_lt_iff_lt_mul (by decide : 0 < 4)).2
    (by rw [← modulus_eq]; exact ha)⟩
  obtain ⟨i, hi⟩ := Finite.surjective_of_injective (index_injective k) x
  have hz : 5^i.val % Modulus k / 4 = a / 4 := congrArg Fin.val hi
  have hm := five_modulus_mod_four k i.val
  exact ⟨i.val, i.isLt, by omega⟩

theorem column_equal_canonical {k a b : ℕ}
    (ha : a < Modulus k) (hb : b < Modulus k) (h₁ : a%4=1) (h₂ : b%4=1)
    (d : Bit) (h : ∀ t, Column k a t + Column k b t = d) : a=b := by
  obtain ⟨i,hi,ei⟩ := represents ha h₁
  obtain ⟨j,hj,ej⟩ := represents hb h₂
  have eq : i = j := by
    apply shifts_distinct hi hj (d + (↑(5^i / Modulus k) + ↑(5^j / Modulus k)))
    intro t
    rw [column_five, column_five, ei, ej, add_add_add_comm, h]
  subst j
  exact ei.symm.trans ej

theorem quotients {n a b u : ℕ} (hs : a+b=n*u) (ha : 0 < a % n) (hn : 0<n) :
    a/n + b/n + 1 = u := by
  have har := Nat.mod_add_div a n
  have hbr := Nat.mod_add_div b n
  have h₁ : a/n+b/n < u := by
    apply (Nat.mul_lt_mul_left hn).mp
    rw [Nat.mul_add]
    omega
  have h₂ : u < a/n + b/n + 2 := by
    apply (Nat.mul_lt_mul_left hn).mp
    rw [Nat.mul_add, Nat.mul_add, Nat.mul_two]
    have ar := Nat.mod_lt a hn
    have br := Nat.mod_lt b hn
    omega
  omega

theorem column_neg {k a : ℕ} (ha : a < Modulus k) (ho : a%2=1) (t : ℕ) :
    Column k (Modulus k - a) t = Column k a t := by
  have hs : a*5^t + (Modulus k - a)*5^t = Modulus k * 5^t := by
    rw [← add_mul, Nat.add_sub_of_le ha.le]
  have hp : 0 < a * 5^t % Modulus k := by
    have he := Nat.mod_mod_of_dvd (a*5^t)
      (show 2 ∣ Modulus k by rw [modulus_eq]; omega)
    have h5 := five_mod_four t
    rw [Nat.mul_mod a (5^t) 2, ho, show 5^t % 2 = 1 by omega] at he
    omega
  have ht := congrArg (Nat.cast (R:=Bit)) (quotients hs hp (modulus_pos k))
  rw [Nat.cast_add, Nat.cast_add, Nat.cast_one, Nat.cast_pow, Nat.cast_ofNat, five_odd] at ht
  exact (bit_sum_zero (add_right_cancel (ht.trans (zero_add 1).symm))).symm

theorem odd_rep {k a : ℕ} (ha : a < Modulus k) (ho : a%2=1) :
    ∃ r < Modulus k, r%4=1 ∧ (a=r ∨ a+r=Modulus k) ∧ Column k a = Column k r := by
  by_cases hc : a%4=1
  · exact ⟨a,ha,hc,Or.inl rfl,rfl⟩
  have h4 := modulus_eq k
  exact ⟨Modulus k - a, by omega, by omega, Or.inr (by omega),
    (funext (column_neg ha ho)).symm⟩

theorem column_injective_unsigned {k a b : ℕ} (ha : a < Modulus k) (hb : b < Modulus k)
    (hoa : a%2=1) (hob : b%2=1) (d : Bit)
    (h : ∀ t, Column k a t + Column k b t = d) :
    (a=b ∨ a+b=Modulus k) ∧ d=0 := by
  obtain ⟨r, hr, hr4, er, ar⟩ := odd_rep ha hoa
  obtain ⟨s, hs, hs4, es, bs⟩ := odd_rep hb hob
  rw [ar,bs] at h
  have eq := column_equal_canonical hr hs hr4 hs4 d h
  subst s
  exact ⟨by omega, (h 0).symm.trans (bit_twice _)⟩


theorem column_split {k a : ℕ} (ha : a < 2 * Modulus k) (t : ℕ) :
    Column k a t = Column k (a % Modulus k) t +
      (if a < Modulus k then 0 else 1) := by
  rw [column_remainder]
  split
  · rename_i hlo
    rw [Nat.div_eq_of_lt hlo, Nat.cast_zero]
  · rename_i hhi
    have he : a / Modulus k = 1 :=
      Nat.div_eq_of_lt_le (by simpa using le_of_not_gt hhi) (by simpa using ha)
    rw [he,Nat.cast_one]

theorem signed_columns {k a b : ℕ} (ha : a < 2 * Modulus k) (hb : b < 2 * Modulus k)
    (hoa : a%2=1) (hob : b%2=1) (d : Bit)
    (h : ∀ t, Column k a t + Column k b t = d) :
    (d = 0 ∧ (a=b ∨ a+b=Modulus k ∨ a+b=3 * Modulus k)) ∨
    (d = 1 ∧ (a+b=2 * Modulus k ∨ a + Modulus k=b ∨ b + Modulus k=a)) := by
  have hma := Nat.mod_lt a (modulus_pos k)
  have hmb := Nat.mod_lt b (modulus_pos k)
  have hd : 2 ∣ Modulus k := by rw [modulus_eq]; omega
  have ha' := (Nat.mod_mod_of_dvd a hd).trans hoa
  have hb' := (Nat.mod_mod_of_dvd b hd).trans hob
  let x : Bit := if a < Modulus k then 0 else 1
  let y : Bit := if b < Modulus k then 0 else 1
  have hc (t : ℕ) :
      Column k (a % Modulus k) t + Column k (b % Modulus k) t = d + (x + y) := by
    specialize h t
    rw [column_split ha, column_split hb, add_add_add_comm] at h
    rw [← h]
    change _ = _ + (x+y) + (x+y)
    rw [add_assoc, bit_twice, add_zero]
  obtain ⟨he,hd'⟩ := column_injective_unsigned hma hmb ha' hb' _ hc
  have hxy := bit_sum_zero hd'
  by_cases ha0 : a < Modulus k
  · rw [Nat.mod_eq_of_lt ha0] at he
    by_cases hb0 : b < Modulus k
    · rw [Nat.mod_eq_of_lt hb0] at he
      exact Or.inl ⟨by simpa [x,y,ha0,hb0] using hxy, by omega⟩
    · rw [Nat.mod_eq_sub_mod (by omega : b ≥ Modulus k),
        Nat.mod_eq_of_lt (by omega : b - Modulus k < Modulus k)] at he
      exact Or.inr ⟨by simpa [x,y,ha0,hb0] using hxy, by omega⟩
  · rw [Nat.mod_eq_sub_mod (by omega : a ≥ Modulus k),
      Nat.mod_eq_of_lt (by omega : a - Modulus k < Modulus k)] at he
    by_cases hb0 : b < Modulus k
    · rw [Nat.mod_eq_of_lt hb0] at he
      exact Or.inr ⟨by simpa [x,y,ha0,hb0] using hxy, by omega⟩
    · rw [Nat.mod_eq_sub_mod (by omega : b ≥ Modulus k),
        Nat.mod_eq_of_lt (by omega : b - Modulus k < Modulus k)] at he
      exact Or.inl ⟨by simpa [x,y,ha0,hb0] using hxy, by omega⟩

theorem residue_independent (k : ℕ) (c : ℕ → Bit) (b : Bit)
    (h : ∀ t, ∑ i ∈ range (2^k), c i * Column k (5^i % Modulus k) t = b) :
    ∀ i < 2^k, c i = 0 := by
  apply powers_of_five k c (b + ∑ i ∈ range (2^k), c i * ↑(5^i / Modulus k))
  intro t
  simp_rw [column_five, mul_add]
  rw [sum_add_distrib,h]

end TraversalArithmetic
