import JetWords.Norm

namespace JetWords

/-! Integer formulas for a signed quadratic model. Input degree, graph length
and positions are parameters. Each coordinate occupies 448 bits. -/

def precision : ℕ := 128
def places : ℕ := 448
def bias : ℕ := 432
def scale : ℤ := 2^precision
def limit : ℤ := 2^144

/-- One every `gap` digits, `count` times. -/
def ones (gap count : ℕ) : ℤ :=
  ↑(((2 : ℕ)^(places * gap * count) - 1) / (2^(places * gap) - 1))

structure Layout where
  n : ℕ
  k : ℕ

def Layout.size (m : Layout) : ℕ := m.n * m.n + m.k
def Layout.tall (m : Layout) : ℤ := ones m.n m.n
def Layout.short (m : Layout) : ℤ := ones 1 m.n
def Layout.long (m : Layout) : ℤ := ones 1 m.size
def Layout.valid (m : Layout) : Bool := decide (0 < m.n ∧ m.size ≤ 32768)

def singleton (i : ℕ) : ℤ := ↑((1:ℕ) <<< (places * i))
def cut (s : ℕ) (mask z : ℤ) := divideWord s (bias-s) mask z
def total (mask z : ℤ) := normWord places bias mask z

structure Packed where
  c : ℤ
  a : ℤ
  wide : ℤ
  q : ℤ
  l : ℤ
  h : ℤ
  deriving Inhabited

def Packed.bounded (z : Packed) : Bool := decide (|z.c| + z.l + z.h ≤ limit)

def make (m : Layout) (c a wide q : ℤ) : Packed :=
  ⟨c, a, wide, q, total m.short a, total m.long q⟩

def initial (m : Layout) (i : ℕ) (c a wide l : ℤ) : Packed :=
  ⟨c, a, wide, (↑m.n+1) * singleton (m.n*m.n+i), l, ↑m.n+1⟩

def plus (m : Layout) (x y : Packed) : Packed :=
  make m (x.c+y.c) (x.a+y.a) (x.wide+y.wide) (x.q+y.q)

def minus (m : Layout) (x y : Packed) : Packed :=
  make m (x.c-y.c) (x.a-y.a) (x.wide-y.wide) (x.q-y.q)

def tail (m : Layout) (x y : Packed) : ℤ :=
  (x.l*y.h + y.l*x.h + x.h*y.h) / scale + (m.n : ℤ) + m.size + 2

def times (m : Layout) (i : ℕ) (x y : Packed) : Packed :=
  make m
    (x.c*y.c/scale)
    (cut precision m.short (x.a*y.c + y.a*x.c))
    (cut precision m.tall (x.wide*y.c + y.wide*x.c))
    (cut (precision+1) m.long
      (2*(x.q*y.c + y.q*x.c) + x.a*y.wide + y.a*x.wide) +
        tail m x y * singleton (m.n*m.n+i))

structure Row where
  c : ℤ
  a : ℤ
  q : ℤ
  weight : ℤ

def startRow : Row := ⟨0,0,0,0⟩

def rowAdd (v : ℤ) (x : Packed) (r : Row) : Row :=
  ⟨r.c + v*x.c, r.a + v*x.a, r.q + v*x.q, r.weight + |v|⟩

def rowBound (m : Layout) (r : Row) (i : ℕ) (numer denom : ℤ) : ℤ :=
  |denom * r.c| + total m.short (denom * r.a - numer * singleton i) +
    total m.long (denom * r.q)

def checkRow (m : Layout) (r : Row) (i : ℕ) (numer denom : ℤ) : Bool :=
  decide (0 < numer ∧ 0 < denom ∧ i < m.n ∧
    denom * r.weight * limit + numer < 2^bias ∧
    rowBound m r i numer denom < numer)

end JetWords
