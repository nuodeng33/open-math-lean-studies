import KSFullMoment
import KSFullSix

namespace KSFull
open NineTable Finset

def qform (h : I → ℤ) (a b : W) := ∑ i, h i * crossForm i a b
def twoKernel (f : I → I → ℤ) (a b c d : W) :=
  ∑ i, ∑ j, f i j * (crossForm i a b * crossForm j c d)
def fourKernel (f : I → I → ℤ) (a b c d : W) :=
  twoKernel f a b c d - twoKernel f a c b d + twoKernel f a d b c

def mixed (xs : List Mixed) (a b c d : W) :=
  (xs.map fun w => w.m^2 * square (qform w.q) a b c d).sum

theorem twoRankOne (u : ℤ) (h : I → ℤ) (a b c d : W) :
    twoKernel (fun i j => u * h i * h j) a b c d =
        u * (qform h a b * qform h c d) := by
  simp only [twoKernel,qform,sum_mul,mul_sum]
  conv_rhs => rw [sum_comm]
  refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => ?_
  ring

theorem fourRankOne (u : ℤ) (h : I → ℤ) (a b c d : W) :
    fourKernel (fun i j => u * h i * h j) a b c d =
        u * square (qform h) a b c d := by
  simp only [fourKernel,square,twoRankOne,mul_add,mul_sub]

theorem fourPlus (f g : I → I → ℤ) (a b c d : W) :
    fourKernel (fun i j => f i j + g i j) a b c d =
      fourKernel f a b c d + fourKernel g a b c d := by
  simp only [fourKernel,twoKernel,add_mul,sum_add_distrib]
  ring

def moments (xs : List Mixed) (i j : I) :=
   (xs.map fun w => w.m^2 * w.q i * w.q j).sum

theorem mixedUnfold (xs : List Mixed) (a b c d : W) :
    mixed xs a b c d = fourKernel (moments xs) a b c d := by
  induction xs with
  | nil => simp [mixed,fourKernel,twoKernel,moments]
  | cons w xs ih =>
    have h : moments (w::xs) = fun i j => w.m^2 * w.q i * w.q j + moments xs i j := by
      funext i j
      simp [moments]
    rw [show mixed (w::xs) a b c d =
        w.m^2 * square (qform w.q) a b c d + mixed xs a b c d by simp [mixed]]
    rw [ih,h,fourPlus,fourRankOne]

def ident (i j : I) : ℤ := if i = j then 2816 else 0

theorem twoDiag (a b c d : W) :
    twoKernel ident a b c d =
       2816 * ∑ i, crossForm i a b * crossForm i c d := by
  simp only [twoKernel, ident, ite_mul, zero_mul, sum_ite_eq, mem_univ, ite_true, mul_sum]

theorem fourDiag (a b c d : W) :
    fourKernel ident a b c d =
       2816 * ∑ i, square (crossForm i) a b c d := by
  simp only [fourKernel,twoDiag,square,sum_add_distrib,sum_sub_distrib,mul_add,mul_sub]

theorem matrixEq :
    moments XYRows = fun i j =>
        ident i j + 1408*h0 i*h0 j + 1408*h1 i*h1 j +
        1408*h2 i*h2 j + (-384)*h3 i*h3 j := by
  funext i j
  change quad i j = _
  rw [crossQ,cross]
  have h : 2816 * delta i.1 j.1 * delta i.2 j.2 = ident i j := by
    unfold delta ident
    simp only [Prod.ext_iff]
    split_ifs <;> first | rfl | omega | simp_all
  rw [h]
  ring

theorem decompose (a b c d : W) :
    mixed XYRows a b c d = 2816 * (∑ i, square (crossForm i) a b c d) +
        1408*(square (qform h0) a b c d + square (qform h1) a b c d +
        square (qform h2) a b c d) - 384*square (qform h3) a b c d := by
  rw [mixedUnfold,matrixEq]
  simp only [fourPlus,fourRankOne,fourDiag]
  ring

/-- The weighted zeroth, second, and fourth coefficients in the transformed
slot product. Both sides of (610.2) were doubled to clear denominators.
All computations take place at the actual scale ℓ=√2. -/
def coeff0 : ℤ := (-8)^4 * mass4
def coeff2 (a b : W) : ℤ :=
  (-8)^4 * 2 * qform linear a b
def coeff4 (a b c d : W) : ℤ :=
  (-8)^5 * fourth XRows a.1 b.1 c.1 d.1 +
  (-8)^3 * 4^4 * fourth YRows a.2 b.2 c.2 d.2 +
  (-8)^4 * 2^2 * mixed XYRows a b c d

def omega (a b c d : W) : ℤ :=
   (∑ i, sg i * square (diagForm i) a b c d)
       - square (qform h0) a b c d - square (qform h1) a b c d -
         square (qform h2) a b c d

def z (a b c d : W) : ℤ := coeff4 a b c d / 4096

theorem rank0 : coeff0 = 4 * 2^8 * 29696 := by
  rw [coeff0,massCheck]
  norm_num

theorem rank2 (a b : W) : coeff2 a b = 0 := by
  simp [coeff2,qform,meanZero]

theorem integral (a b c d : W) :
    coeff4 a b c d =
       4096*(-5632*omega a b c d - 1536*square (qform h3) a b c d) := by
  have x : pureMoment XRows = fun i j k l => 1408 * W4 i j k l :=
     funext fun i => funext fun j => funext fun k => funext (momentX i j k)
  have y : pureMoment YRows = fun i j k l => 352 * W4 i j k l :=
     funext fun i => funext fun j => funext fun k => funext (momentY i j k)
  rw [coeff4, fourthUnfold, fourthUnfold, x, y, evaluateW4, evaluateW4, decompose,
    omega,axesSix]
  ring

theorem closedForm (a b c d : W) :
    z a b c d = -5632*omega a b c d - 1536*square (qform h3) a b c d := by
  rw [z,integral]
  omega

end KSFull
