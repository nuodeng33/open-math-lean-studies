import KSFullPolar

namespace KSFull
open NineTable Finset

def t0 (x y : Vec4) : ℤ := x.a*y.b-x.b*y.a + (x.c*y.d-x.d*y.c)
def t1 (x y : Vec4) : ℤ := x.a*y.c-x.c*y.a - (x.b*y.d-x.d*y.b)
def t2 (x y : Vec4) : ℤ := x.a*y.d-x.d*y.a + (x.b*y.c-x.c*y.b)
def t3 (x y : Vec4) : ℤ := x.a*y.b-x.b*y.a - (x.c*y.d-x.d*y.c)
def t4 (x y : Vec4) : ℤ := x.a*y.c-x.c*y.a + (x.b*y.d-x.d*y.b)
def t5 (x y : Vec4) : ℤ := x.a*y.d-x.d*y.a - (x.b*y.c-x.c*y.b)

def two (i : Fin 6) : Pairing Vec4 := ![t0,t1,t2,t3,t4,t5] i

def sg (i : Fin 6) : ℤ := if i.val < 3 then 1 else -1
def changeY (i : Fin 6) : ℤ := if i.val = 3 then -1 else 1

def self (i : Fin 6) (a b : X) := ∑ j, two i (a j) (b j)
def diagForm (i : Fin 6) (a b : W) :=
  self i a.1 b.1 + changeY i * self i a.2 b.2

def crossForm (u : I) (a b : W) :=
  t3 (a.1 u.1) (b.2 u.2) - t3 (b.1 u.1) (a.2 u.2)

def square {V : Type} (q : Pairing V) (a b c d : V) :=
  q a b * q c d - q a c * q b d + q a d * q b c

def both {V : Type} (p q : Pairing V) (a b c d : V) :=
  p a b * q c d - p a c * q b d + p a d * q b c +
  q a b * p c d - q a c * p b d + q a d * p b c

theorem swatch (a b c d : Vec4) :
    (∑ i, sg i * (two i a b * two i c d)) = 2*det a b c d := by
  simp [Fin.sum_univ_succ,sg,two,t0,t1,t2,t3,t4,t5,det]
  ring

theorem swatchMix (a b c d : Vec4) :
    (∑ i, sg i * (two i a b * (changeY i * two i c d))) =
      2*(t3 a c * t3 b d - t3 a d * t3 b c) := by
  simp [Fin.sum_univ_succ,sg,changeY,two,t0,t1,t2,t3,t4,t5]
  ring

theorem blockPure (a b c d : X) :
    (∑ i, sg i * (self i a b * self i c d)) =
       ∑ j, ∑ k, 2*det (a j) (b j) (c k) (d k) := by
  simp only [self, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => swatch _ _ _ _

theorem blockMix (a b c d : X) :
    (∑ i, sg i * (self i a b * (changeY i * self i c d))) =
       ∑ j, ∑ k, 2*(t3 (a j) (c k) * t3 (b j) (d k)
          - t3 (a j) (d k) * t3 (b j) (c k)) := by
  simp only [self, sum_mul, mul_sum]
  rw [sum_comm]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun j _ => ?_
  rw [sum_comm]
  exact sum_congr rfl fun k _ => swatchMix _ _ _ _

theorem det_acbd (a b c d : Vec4) : det a c b d = -det a b c d := by
  unfold det
  ring

theorem det_adbc (a b c d : Vec4) : det a d b c = det a b c d := by
  unfold det
  ring

theorem pureAxes (a b c d : X) :
    (∑ i, sg i * square (self i) a b c d) = 2 * pairing4 a b c d := by
  simp only [square,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [blockPure,blockPure,blockPure,pairing4]
  simp only [mul_sum,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  rw [det_acbd (a i) (b j) (c i) (d j),det_adbc (a i) (b j) (c j) (d i)]
  ring

theorem squareDiag (i : Fin 6) (a b c d : W) :
    square (diagForm i) a b c d =
      square (self i) a.1 b.1 c.1 d.1 + square (self i) a.2 b.2 c.2 d.2 +
      (self i a.1 b.1 * (changeY i * self i c.2 d.2)
        - self i a.1 c.1 * (changeY i * self i b.2 d.2)
        + self i a.1 d.1 * (changeY i * self i b.2 c.2)
        + self i c.1 d.1 * (changeY i * self i a.2 b.2)
        - self i b.1 d.1 * (changeY i * self i a.2 c.2)
        + self i b.1 c.1 * (changeY i * self i a.2 d.2)) := by
  unfold square diagForm changeY
  split <;> ring

theorem axesSix (a b c d : W) :
    (∑ i, sg i * square (diagForm i) a b c d) =
    2 * pairing4 a.1 b.1 c.1 d.1 + 2 * pairing4 a.2 b.2 c.2 d.2 -
    2 * ∑ j : I, square (crossForm j) a b c d := by
  simp only [squareDiag,mul_add,mul_sub,sum_add_distrib,sum_sub_distrib]
  rw [pureAxes,pureAxes,blockMix,blockMix,blockMix,blockMix,blockMix,blockMix,
     Fintype.sum_prod_type]
  conv_rhs => rw [sub_eq_add_neg]
  rw [add_right_inj]
  simp only [mul_sum,← sum_neg_distrib,← sum_add_distrib,← sum_sub_distrib]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  simp only [square, crossForm]
  ring

end KSFull
