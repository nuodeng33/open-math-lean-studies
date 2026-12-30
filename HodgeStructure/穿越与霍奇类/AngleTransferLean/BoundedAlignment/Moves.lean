import BoundedAlignment.Survey

namespace BoundedAlignment

abbrev Mark := Nat × Int × Int
abbrev Route := List (Mark × Word)

def insertNat (x : Nat) : List Nat → List Nat
  | [] => [x]
  | y::ys => if x ≤ y then x::y::ys else y::insertNat x ys

def repr (w : Word) (m : Nat) (a b c d : Int) : Bool :=
  let t := m/w.1
  m%w.1 == 0 &&
    [t*w.2.1,t*w.2.2.1,t*w.2.2.2.1,t*w.2.2.2.2] ==
      ([a,b,c,d].map (fun j => (j%(m:Int)).toNat)).foldr insertNat []

def X (w : Word) (m : Nat) (D B : Int) : Bool :=
  repr w m (D+B) (D+B) (-2*D) (-2*B)

def Z (w : Word) (m : Nat) (D B : Int) : Bool :=
  let h : Int := m/2
  repr w m (D+h) B (-D) (-B-h)

def good (m : Int) (D B : Int) : Bool :=
  (2*D)%m != 0 && (2*B)%m != 0 && (D+B)%m != 0

def basic (L : Nat) (x y : Word) (r : Mark) : Bool :=
  let (kind,a,b) := r
  let m := 6*L
  let h : Int := 3*L
  let t : Int := 2*L
  let quad := good m a b
  let tri := (3*a)%(m:Int) != 0
  let c := -2*b-a
  let quart := (b==(L:Int) || b== -(L:Int)) && (2*a)%(m:Int) != 0 && (2*c)%(m:Int) != 0
  let T := fun w => repr w m a a a (-3*a)
  let W := fun w => repr w m a a (t-a) (-t-a)
  let F := fun w => repr w m (2*a) a c (2*c)
  let H := fun w => repr w m b b (a+h) (b-a)
  0 < L && canonical x && canonical y &&
    match kind with
    | 0 => quad && X x m a b && Z y m a b
    | 1 => quad && Z x m a b && X y m a b
    | 2 => quad && X x m a b && good m a (-h-b) && X y m a (-h-b)
    | 3 => tri && T x && W y
    | 4 => tri && W x && T y
    | 5 => quart && F x && H y
    | 6 => quart && H x && F y
    | 7 => m%14 == 0 &&
        (((x == (14,3,7,9,9) || x == (14,1,9,9,9)) && y == (14,3,4,9,12)) ||
         (x == (14,1,5,11,11) && y == (14,2,5,10,11)))
    | _ => false

def relay : Word := (28,3,11,21,21)

def shortcut (L : Nat) (x y : Word) : Bool :=
  x==(28,3,17,18,18) && y==(14,3,7,9,9) &&
    basic L x relay (2,225,99) && basic L relay y (1,126,198) && lineOK L x y false

def allowed (L : Nat) (x y : Word) (r : Mark) : Bool :=
  if r.1 == 8 then shortcut L x y else basic L x y r

theorem no_twist {L : Nat} {x y : Word} (h : shortcut L x y) :
    basic L x relay (2,225,99) ∧ basic L relay y (1,126,198) ∧
      ∀ j : Nat, Nat.Coprime j L → reading x j = reading y j := by
  simp only [shortcut, Bool.and_eq_true] at h
  exact ⟨h.1.1.2, h.1.2, line_all h.2⟩

def weight (r : Mark) : Nat :=
  match r.1 with
  | 3 | 4 | 7 | 8 => 0
  | _ => 1

def pathOK (L : Nat) (x : Word) : Route → Bool
  | [] => true
  | (r,y)::s => allowed L x y r && pathOK L y s

def cost : Route → Nat
  | [] => 0
  | (r,_)::s => weight r + cost s

def terminal (x : Word) : Route → Word
  | [] => x
  | (_,y)::s => terminal y s

inductive Chain (L : Nat) : Word → Word → Nat → Prop
  | stop (x) : Chain L x x 0
  | hop {x y z c r} : allowed L x y r → Chain L y z c → Chain L x z (weight r+c)

theorem path_sound {L : Nat} {x : Word} {p : Route} (h : pathOK L x p) :
    Chain L x (terminal x p) (cost p) := by
  induction p generalizing x with
  | nil => exact .stop _
  | cons v s ih =>
    rcases v with ⟨r,y⟩
    simp only [pathOK, Bool.and_eq_true] at h
    exact .hop h.1 (ih h.2)

abbrev Certificate := Word × Bool × Route
abbrev Frame := Nat × Word

def goodRow (T : Nat → Frame) (v : Certificate) : Bool :=
  let (x,b,p) := v
  let (m,z) := T (tag x)
  canonical x && probes x && canonical z && decide (cost p ≤ 2) && pathOK m x p &&
    lineOK m (terminal x p) z b

def reaches (x : Word) (q : Frame) : Prop :=
  ∃ (y : Word) (c : Nat) (rev : Bool), c ≤ 2 ∧ Chain q.1 x y c ∧
    ∀ j : Nat, Nat.Coprime j q.1 → signs rev (reading y j) (reading q.2 j)

theorem row_sound {T : Nat → Frame} {v : Certificate} (h : goodRow T v) :
    probes v.1 ∧ reaches v.1 (T (tag v.1)) := by
  rcases v with ⟨x,b,p⟩
  simp only [goodRow, Bool.and_eq_true, decide_eq_true_eq] at h
  obtain ⟨⟨⟨⟨⟨_,hp⟩,_⟩,hc⟩,hs⟩,ht⟩ := h
  exact ⟨hp,terminal x p,cost p,b,hc,path_sound hs,line_all ht⟩

end BoundedAlignment
