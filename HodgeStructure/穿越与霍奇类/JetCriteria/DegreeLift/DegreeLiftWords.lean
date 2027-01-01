import DegreeLiftMark

/-!
Free integer combinations of nonzero rational residue classes.
The coordinates of an element are all its evaluations against functions
constant under simultaneous scaling of numerator and denominator. Singleton
tests are included, so this is an injective model of the free group.
-/
namespace DegreeLift

structure Probe where
  atLevel : Nat → Nat → Int
  scale : ∀ d a k, 0 < k → atLevel (k*d) (k*a) = atLevel d a

structure Word where
  eval : Probe → Int

instance : Zero Word := ⟨⟨fun _ => 0⟩⟩
instance : Add Word := ⟨fun x y => ⟨fun f => x.eval f + y.eval f⟩⟩
instance : Neg Word := ⟨fun x => ⟨fun f => -x.eval f⟩⟩
instance : Sub Word := ⟨fun x y => ⟨fun f => x.eval f - y.eval f⟩⟩

@[simp] theorem eval_zero (f : Probe) : (0 : Word).eval f = 0 := rfl
@[simp] theorem eval_add (x y : Word) (f : Probe) :
    (x+y).eval f = x.eval f + y.eval f := rfl
@[simp] theorem eval_neg (x : Word) (f : Probe) : (-x).eval f = -x.eval f := rfl
@[simp] theorem eval_sub (x y : Word) (f : Probe) :
    (x-y).eval f = x.eval f - y.eval f := rfl

theorem eval_ext {x y : Word} (h : ∀ f, x.eval f = y.eval f) : x = y := by
  cases x
  cases y
  exact congrArg Word.mk (funext h)

def letter (d a : Nat) : Word := ⟨fun f => f.atLevel d a⟩

theorem lift_letter (d a k : Nat) (hk : 0 < k) :
    letter (k*d) (k*a) = letter d a :=
  eval_ext fun f => f.scale _ _ _ hk

def pointProbe (m n : Nat) : Probe where
  atLevel d a := if n*d = a*m then 1 else 0
  scale d a k hk := by
    rw [Nat.mul_left_comm n k d, Nat.mul_assoc]
    have h : k * (n*d) = k * (a*m) ↔ n*d = a*m :=
      ⟨Nat.eq_of_mul_eq_mul_left hk, congrArg (fun z => k*z)⟩
    simp only [h]

theorem letter_eq_iff {d m a n : Nat} (hd : 0 < d) (hm : 0 < m) :
    letter d a = letter m n ↔ n*d = a*m := by
  constructor
  · intro h
    have h' := congrArg (fun x => x.eval (pointProbe m n)) h
    change (if n*d = a*m then (1 : Int) else 0) =
      (if n*m = n*m then (1 : Int) else 0) at h'
    simpa using h'
  · intro h
    rw [← lift_letter d a m hm, ← lift_letter m n d hd, Nat.mul_comm m d,
        Nat.mul_comm m a, ← h, Nat.mul_comm n d]

def tuple (d : Nat) : List Nat → Word
  | [] => 0
  | a :: xs => letter d a + tuple d xs

def Valid (d : Nat) (xs : List Nat) : Prop := ∀ a ∈ xs, 0 < a ∧ a < d

/-- Nonzero letters at level d, allowing arbitrary integer coefficients. -/
def InLevel (d : Nat) (x : Word) : Prop :=
  ∃ xs ys : List Nat, Valid d xs ∧ Valid d ys ∧ x = tuple d xs - tuple d ys

theorem tuple_in_level {d : Nat} {xs : List Nat} (h : Valid d xs) :
    InLevel d (tuple d xs) := by
  exact ⟨xs, [], h, by simp [Valid], eval_ext (by intro f; simp [tuple])⟩

inductive Span (seed : Word → Prop) : Word → Prop
  | gen {x} (h : seed x) : Span seed x
  | zero : Span seed 0
  | add {x y} (hx : Span seed x) (hy : Span seed y) : Span seed (x+y)
  | neg {x} (hx : Span seed x) : Span seed (-x)

def Balanced (d : Nat) (xs : List Nat) : Prop :=
  1 < d ∧ xs ≠ [] ∧ Valid d xs ∧
    ∀ t : Nat, d.Coprime t →
      2 * (xs.map (fun a => t*a % d)).sum = xs.length * d

def HodgeGen (x : Word) : Prop :=
  ∃ d xs, Balanced d xs ∧ x = tuple d xs

def HodgeAt (d : Nat) (x : Word) : Prop := InLevel d x ∧ Span HodgeGen x

inductive LinearGen : Word → Prop
  | pair {d a} (ha : 0 < a) (had : a < d) :
      LinearGen (letter d a + letter d (d-a))
  | half {k} (hk : 0 < k) : LinearGen (letter (2*k) k)

def LinearAt (d : Nat) (x : Word) : Prop := InLevel d x ∧ Span LinearGen x

/-- The p preimages in a standard tuple, including multiplication by a unit. -/
def firstLetters (d k i t p : Nat) : Word :=
  tuple d ((List.range p).map fun j => t*(i+j*k) % d)

def standardWord (p k i t : Nat) : Word :=
  firstLetters (p*k) k i t p +
  letter (p*k) (t*(p*k - (p*i) % (p*k)) % (p*k)) +
  (if p = 2 then letter (p*k) (t*k % (p*k)) else 0)

def StandardGen (d : Nat) (x : Word) : Prop :=
  ∃ p k i t, d = p*k ∧ Prime p ∧ 3 ≤ k ∧ i < d ∧
    ¬ p ∣ i ∧ ¬ k ∣ i ∧ d.Coprime t ∧ x = standardWord p k i t

def StandardAt (d : Nat) := Span (StandardGen d)

def StandardAny (x : Word) : Prop := ∃ d, StandardGen d x

def Plus (P Q : Word → Prop) (x : Word) : Prop :=
  ∃ y z, P y ∧ Q z ∧ x = y + z

def UsualAt (d : Nat) := Plus (LinearAt d) (StandardAt d)
def UsualAny := Plus (Span LinearGen) (Span StandardAny)

/-- Signed unit lists give the ℓ¹ quotient length. Repeated symbols encode
absolute coefficients. Opposite signs may always be cancelled before minimizing. -/
def HasRep (d : Nat) (P : Word → Prop) (x : Word) (n : Nat) : Prop :=
  ∃ xs ys : List Nat, Valid d xs ∧ Valid d ys ∧
    P (x - (tuple d xs - tuple d ys)) ∧ xs.length + ys.length = n

theorem least_nat {P : Nat → Prop} (h : ∃ m, P m) :
    ∃ n, P n ∧ ∀ r, P r → n ≤ r := by
  obtain ⟨m,hm⟩ := h
  induction m using Nat.strongRecOn with
  | ind m ih =>
    by_cases e : ∃ r, r < m ∧ P r
    · obtain ⟨r,hr,he⟩ := e
      exact ih r hr he
    · refine ⟨m,hm,?_⟩
      intro r hr
      exact Nat.le_of_not_gt (fun hlt => e ⟨r,hlt,hr⟩)

open Classical in
noncomputable def minimum (P : Nat → Prop) : Nat :=
  if h : ∃ m, P m then Classical.choose (least_nat h) else 0

theorem minimum_spec {P : Nat → Prop} (h : ∃ m, P m) :
    P (minimum P) ∧ ∀ r, P r → minimum P ≤ r := by
  rw [minimum, dite_eq_left h]
  exact Classical.choose_spec (least_nat h)

noncomputable def levelLength (d : Nat) (x : Word) : Nat := minimum (HasRep d (UsualAt d) x)
noncomputable def liftedLength (x : Word) : Nat :=
  minimum (fun n => ∃ d, 1 < d ∧ HasRep d UsualAny x n)

def Unbounded (f : Nat → Nat) : Prop := ∀ m, ∃ d, m < f d
def FiniteFibres (f : Nat → Nat) : Prop :=
  ∀ v, ∃ ds : List Nat, ∀ d, f d = v ↔ d ∈ ds

def LowerBound (f : Nat → Nat) : Prop :=
  ∀ d, 1 < d → ∀ x, HodgeAt d x → ¬UsualAt d x → f d ≤ levelLength d x

/-- MMRV, 2609.27301v2, Conjecture 4.1 with its own level d. -/
def Conjecture41 : Prop :=
  ∃ f : Nat → Nat, Unbounded f ∧ FiniteFibres f ∧ LowerBound f

end DegreeLift
