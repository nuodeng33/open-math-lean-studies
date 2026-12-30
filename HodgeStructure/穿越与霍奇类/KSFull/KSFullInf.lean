import KSFullCross
namespace KSFull
open NineTable Finset

abbrev C := Fin 32
def unit4 (i j : ℕ) : Vec4 :=
  ⟨if i=4*j then 1 else 0,if i=4*j+1 then 1 else 0,
   if i=4*j+2 then 1 else 0,if i=4*j+3 then 1 else 0⟩

def letter (i : C) : W := (fun j => unit4 i.val j.val, fun j => unit4 i.val (j.val+4))

def lift2 (f : Pairing W) (i j : C) : ℤ := f (letter i) (letter j)
def lift4 (f : Four W) (i j k l : C) : ℤ := f (letter i) (letter j) (letter k) (letter l)

def deriv2 (b : Signed) (p : Pairing C) (x y : C) :=
    (b x).2 * p (b x).1 y + (b y).2 * p x (b y).1
def deriv4 (b : Signed) (q : Four C) (w x y z : C) :=
    (b w).2 * q (b w).1 x y z + (b x).2 * q w (b x).1 y z +
    (b y).2 * q w x (b y).1 z + (b z).2 * q w x y (b z).1

theorem leibniz (b : Signed) (p : Pairing C) (a x c d : C) :
    deriv4 b (square p) a x c d = both p (deriv2 b p) a x c d := by
  simp only [square,deriv4,both,deriv2]
  ring

def metric (i : V) : ℤ := if i < 2 then 1 else -1

def head : Pairing C := lift2 (diagForm 0)

def leg (i : V) : Pairing C :=
  ![lift2 (diagForm 1),lift2 (diagForm 2),lift2 (diagForm 3),
    lift2 (diagForm 4),lift2 (diagForm 5),lift2 (qform h0),
    lift2 (qform h1),lift2 (qform h2)] i

def last : Pairing C := lift2 (qform h3)

theorem sumOmega (a b c d : C) :
    lift4 omega a b c d =
       square head a b c d + ∑ i, metric i * square (leg i) a b c d := by
  simp [lift4,omega,sg,head,leg,metric,Fin.sum_univ_succ]
  unfold square lift2
  ring

def act (i : V) : Signed := fun x => ((gamma i x).1, -metric i * (gamma i x).2)
def sep : Signed := fun x => ((halfTest x).1, -(halfTest x).2)

theorem headSquare (g : Signed) (a x y z : C) :
    deriv4 g (lift4 omega) a x y z =
      both head (deriv2 g head) a x y z +
      ∑ i, metric i * both (leg i) (deriv2 g (leg i)) a x y z := by
  simp only [← leibniz]
  simp only [deriv4,sumOmega,mul_add,mul_sum]
  rw [sum_add_distrib,sum_add_distrib,sum_add_distrib]
  have q (i : V) (e b : ℤ) : e * (metric i * b) = metric i * (e*b) := by ring
  simp only [q]
  ring

theorem closedDeriv (g : Signed) (a x y z' : C) :
    deriv4 g (lift4 z) a x y z' =
      -5632 * deriv4 g (lift4 omega) a x y z' -
      1536 * both last (deriv2 g last) a x y z' := by
  rw [← leibniz]
  simp only [deriv4,lift4,closedForm]
  unfold square last lift2
  ring

end KSFull
