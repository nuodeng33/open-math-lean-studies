import KSFullMinor
namespace KSFull
open NineTable Finset

def sv (j : R) (a : W) : Row := fun i => entry (a.1 i) j
def svY (j : R) (a : W) : Row := fun i =>
    ![(a.2 i).b,-(a.2 i).a,-(a.2 i).d,(a.2 i).c] j

def sh (j : R) (a b : W) (h : I → ℤ) : ℤ :=
   evalRow h (sv j a) (svY j b) - evalRow h (sv j b) (svY j a)

def fq (j : R) (h : I → ℤ) (a b : W) := sh j a b h

theorem rowDot (a b : W) (i k : R) (p : ℤ) :
    (∑ j, p * sv j a i * svY j b k) = p * t3 (a.1 i) (b.2 k) := by
  simp [Fin.sum_univ_succ,sv,entry,svY,t3]
  ring

theorem slotSum (h : I → ℤ) (a b : W) :
    (∑ i, fq i h a b) = qform h a b := by
  have s (x y : W) : (∑ i, evalRow h (sv i x) (svY i y)) =
      ∑ j, ∑ k, h (j,k) * t3 (x.1 j) (y.2 k) := by
    unfold evalRow
    rw [sum_comm]
    refine sum_congr rfl fun j _ => ?_
    rw [sum_comm]
    exact sum_congr rfl fun k _ => rowDot _ _ _ _ _
  simp only [fq,sh,sum_sub_distrib,s,qform,Fintype.sum_prod_type,crossForm,mul_sub]

def border2 (A X0 : Q4) (j : R) (a b : W) :=
  one A X0 (sv j a) (svY j b) - one A X0 (sv j b) (svY j a)

def border4 (A X0 : Q4) (j : R) (a b c d : W) :=
  -twice A X0 (sv j a) (sv j b) (svY j c) (svY j d)
   + twice A X0 (sv j a) (sv j c) (svY j b) (svY j d)
   - twice A X0 (sv j a) (sv j d) (svY j b) (svY j c)
   - twice A X0 (sv j c) (sv j d) (svY j a) (svY j b)
   + twice A X0 (sv j b) (sv j d) (svY j a) (svY j c)
   - twice A X0 (sv j b) (sv j c) (svY j a) (svY j d)

theorem borderTwo (A X0 : Q4) (j : R) (a b : W) :
    A.det * border2 A X0 j a b = A.det * fq j (K A X0) a b := by
  simp only [border2, fq, sh, mul_sub, firstMinor]

theorem borderFour (A X0 : Q4) (j : R) (a b c d : W) :
    A.det^2 * border4 A X0 j a b c d =
      A.det * square (fq j (K A X0)) a b c d := by
  unfold border4
  simp only [mul_add, mul_sub, mul_neg, secondMinor, square, fq, sh]
  ring

end KSFull
