import TwinOrderWitness

namespace TwinOrder

structure Tri (g : Group) where
  a : ℕ
  b : ℕ
  c : ℕ
  ha : 0 < a
  ab : a ≤ b
  bc : b ≤ c
  sum : a+b+c = p g

def survives (g : Group) (t : Tri g) (m : ℕ) :=
   ∃ j k l, extendsAt g t.a m j ∧ extendsAt g t.b m k ∧ extendsAt g t.c m l ∧
     j+k+l ≤ m*(p g-3)

theorem forced {g : Group} (t : Tri g) (b : start g ≤ t.b) :
    p g-3 < fixed g t.b + fixed g t.c := by
  have z := t.sum
  have r := t.ha
  have k := t.ab
  have w := t.bc
  unfold fixed
  simp only [b,Nat.le_trans b w,ite_true]
  omega

theorem small {g : Group} {t : Tri g} {m : ℕ} (hm : 0 < m) (h : survives g t m) :
    t.b < start g := by
  by_contra! no
  have l := Nat.mul_lt_mul_of_pos_left (forced t no) hm
  rw [Nat.mul_add] at l
  obtain ⟨i,j,k,_,ey,ez,d⟩ := h
  have q := t.sum
  have r := t.ha
  have y := count (by omega : t.b < p g) ey
  have z := count (by omega : t.c < p g) ez
  omega

def special (g : Group) (t : Tri g) :=
   g = .b ∧ t.a = 1 ∧ t.b = 2 ∧ t.c = 16

theorem dichotomy {g : Group} {t : Tri g} {m : ℕ} (hm : 0 < m)
    (h : survives g t m) :
    special g t ∨ t.a = t.b ∧ t.b < start g := by
  have l := small hm h
  have y := t.ha
  have z := t.ab
  have r := t.sum
  cases g <;> simp [start,p,special] at * <;> omega

end TwinOrder
