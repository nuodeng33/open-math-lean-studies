import Mathlib.Tactic.NoncommRing
import Mathlib.Algebra.Ring.Basic
import Mathlib.Algebra.Module.NatInt

namespace KSSpin

variable {R : Type} [Ring R]

inductive Word (G : R → Prop) : R → Prop
  | one : Word G 1
  | single {a} : G a → Word G (1+a)
  | mul {a b} : Word G a → Word G b → Word G (a*b)

inductive Symbol (G : R → Prop) : R → Prop
  | scalar : Symbol G 1
  | letter {a} : G a → Symbol G a
  | even (x : R) : Symbol G (2 • x)
  | add {x y} : Symbol G x → Symbol G y → Symbol G (x+y)

def Near (n : ℕ) (x : R) : Prop := ∃ z : R, x = 1 + n • z

def Rev (K : R → Prop) (x : R) : Prop := K x ∧ ∃ y, K y ∧ x*y=1

structure Frame (R : Type) [Ring R] where
  e : R
  f : R
  g : R
  ee : e*e=0
  ff : f*f=0
  gg : g*g= -1
  eg : e*g= -(g*e)
  fg : f*g= -(g*f)
  ef : e*f+f*e=1

namespace Frame
variable (T : Frame R)

def p := T.g*T.e
def d := T.g*T.f

theorem prod (u v : R) (hu : u*T.g= -(T.g*u)) : T.g*u*(T.g*v) = u*v := by
  rw [← mul_assoc, mul_assoc T.g u, hu, mul_neg, ← mul_assoc T.g T.g, T.gg]
  noncomm_ring

theorem pp : T.p*T.p=0 := (T.prod T.e T.e T.eg).trans T.ee
theorem dd : T.d*T.d=0 := (T.prod T.f T.f T.fg).trans T.ff

theorem flip : T.p*T.d+T.d*T.p=1 := by
  unfold p d
  rw [T.prod _ _ T.eg,T.prod _ _ T.fg,T.ef]

theorem sandwich : T.p * (T.d*T.p) = T.p := by
  have h := congrArg (fun z => T.p*z) T.flip
  simpa only [mul_add, ← mul_assoc, T.pp, zero_mul, zero_add, mul_one] using h

theorem negate :
    ((1+T.p)*(1+ -T.d)*(1+T.p)) * ((1+T.p)*(1+ -T.d)*(1+T.p)) = -1 := by
  have h : (1+T.p)*(1+ -T.d)*(1+T.p) = T.p-T.d := by
    calc
      _ = T.p-T.d + (1-(T.p*T.d+T.d*T.p)) := by
        noncomm_ring [T.pp,T.sandwich]
      _ = _ := by rw [T.flip,sub_self,add_zero]
  rw [h]
  calc
    _ = -(T.p*T.d+T.d*T.p) := by noncomm_ring [T.pp,T.dd]
    _ = _ := by rw [T.flip]

end Frame

structure Source (R : Type) [Ring R] extends Frame R where
  G : R → Prop
  K : R → Prop
  hp : G toFrame.p
  hd : G toFrame.d
  hneg : ∀ {x}, G x → G (-x)
  hnil : ∀ {x}, G x → x*x=0
  hone : K 1
  hmul : ∀ {x y}, K x → K y → K (x*y)
  hsigned : ∀ {x}, K x → Word G x ∨ Word G (-x)
  hsign : K (-1)
  heven : ∀ {x}, G x → ∀ k : ℕ, K (1 + (2*k) • x)

namespace Source
variable (S : Source R)

theorem negword : Word S.G (-1) := by
  have h := Word.mul (Word.mul (Word.single S.hp) (Word.single (S.hneg S.hd)))
      (Word.single S.hp)
  rw [← S.negate]
  exact Word.mul h h

theorem positive {x : R} (h : Word S.G x ∨ Word S.G (-x)) : Word S.G x := by
  rcases h with h|h
  · exact h
  · simpa only [neg_one_mul,neg_neg] using Word.mul S.negword h

theorem rmul {x y : R} (hx : Rev S.K x) (hy : Rev S.K y) : Rev S.K (x*y) := by
  obtain ⟨hx,a,ha,hxa⟩ := hx
  obtain ⟨hy,b,hb,hyb⟩ := hy
  refine ⟨S.hmul hx hy,b*a,S.hmul hb ha,?_⟩
  rw [← mul_assoc, mul_assoc x y, hyb, mul_one, hxa]

theorem rone : Rev S.K 1 := ⟨S.hone,1,S.hone,one_mul 1⟩

theorem rsign : Rev S.K (-1) := ⟨S.hsign,-1,S.hsign,neg_one_mul (-1) |>.trans (neg_neg 1)⟩

theorem recover {x y : R} (h : Rev S.K y) (hxy : S.K (x*y)) : S.K x := by
  obtain ⟨_,a,ha,hya⟩ := h
  have h' := S.hmul hxy ha
  rwa [mul_assoc, hya, mul_one] at h'

theorem undo {x : R} (h : S.G x) (k : ℕ) :
    (1+k • x) * (1 - k • x) = 1 := by
  have hh : (k • x)*(k • x) = 0 := by
    rw [smul_mul_assoc, mul_smul_comm, S.hnil h, smul_zero, smul_zero]
  rw [add_mul,one_mul,mul_sub,mul_one,hh,sub_zero,sub_add_cancel]

theorem rletter {x : R} (h : S.G x) (k : ℕ) :
    Rev S.K (1 + (2*k) • x) := by
  refine ⟨S.heven h k,1-(2*k) • x,?_,S.undo h (2*k)⟩
  simpa only [smul_neg,sub_eq_add_neg] using S.heven (S.hneg h) k

end Source
end KSSpin
