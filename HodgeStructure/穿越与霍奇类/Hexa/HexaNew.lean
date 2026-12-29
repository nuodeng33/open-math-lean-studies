import HexaWeight

namespace HodgeSix

structure Mukai where
  r : ℚ
  c : Form
  top : ℚ

def pairingM (a b : Mukai) := wedge a.c b.c - a.r*b.top - b.r*a.top
def seed : Mukai := ⟨3, negSeven,-3⟩
def extra : Mukai := ⟨1,scale (1/3) negSeven,-5/9⟩
def old (q : Form) : Mukai := ⟨0,q,wedge negSeven q / 3⟩

theorem orthogonal (q : Form) :
    pairingM seed extra = 0 ∧ pairingM extra (old q) = 0 ∧
    pairingM seed (old q) = 0 ∧ pairingM extra extra = -4/9 := by
  norm_num [pairingM,seed,old,extra,wedge,scale,negSeven,line]
  constructor <;> ring

theorem newSquare :
    (3/2:ℚ)^2*(2*pairingM extra extra) = -2 := by
  rw [(orthogonal theta).2.2.2]
  norm_num

theorem twistChart (w u l : ℚ) :
    18*((w-l)+u-(-14:ℚ)*l/9+(-14:ℚ)*l/18-(-2:ℚ)/3*(l/3)) =
      18*(w+u) := by
  ring

theorem shiftChart (w u l : ℚ) :
    - (18*((w-l)+u-(-14:ℚ)*l/9+(-14:ℚ)*l/18-(-2:ℚ)/3*(l/3)))/12 =
      -(3/2)*(w+u) := by
  rw [twistChart]
  ring

def evenPair (i : Hi) : Block := (i,odd (i,false))
def oddPair (i : Hi) : Block := (i,!(odd (i,false)))

theorem pair_ok (i : Hi) : odd (evenPair i) = false ∧ odd (oddPair i) = true := by
  simp [evenPair,oddPair,odd]

def diagBlock (z : Mark) (b : Block) (l r : Row) (p : ℚ) : ℚ :=
  fromFour (scale p (scale (1/rawRank b) (rawBlock z b))) (qLetters l) (qLetters r)

def gammaEntry (l t : Row) := product (qLetters l) (g2 false (j (qLetters t)))

def readSeven (z : Mark) (k : ℚ) (i : Hi) (l r s t : Row) : ℚ :=
  diagBlock z (evenPair i) l r (1-portion 4) +
  diagBlock z (oddPair i) s t (portion 4) +
  k * ((3/2)^2*(2*pairingM extra extra)) * (2 * portion 4 * (1-portion 4)) *
     (gammaEntry l t + gammaEntry s r)

theorem sevenMatch (z : Mark) (k : ℚ) (i : Hi) (l r s t : Row) :
    readSeven z k i l r s t =
     -(action z (qLetters l) (qLetters r) (evenPair i) +
       action z (qLetters s) (qLetters t) (oddPair i) +
       k * (fifth l t + fifth s r)) := by
  unfold readSeven diagBlock gammaEntry
  rw [actual,actual,gammaFive,gammaFive,newSquare,axes.2.1]
  ring

theorem sevenBundle (z : Mark) (k : ℚ) (i : Hi) (l r s t : Row) :
    readSeven z k i l r s t =
     -(action z (qLetters l) (qLetters r) (evenPair i) +
       action z (qLetters s) (qLetters t) (oddPair i) +
       k * (fifth l t + fifth s r)) ∧
    ∀ u v : ℚ,
      (1-portion 4)*(-4)*u + portion 4*(-3)*2^4/12*v +
       variance (portion 4) 0 (-2) * sq5 l r s t =
         -(inverseImage u v l r s t)/3 :=
  ⟨sevenMatch z k i l r s t,fun u v => purity u v l r s t⟩

end HodgeSix
