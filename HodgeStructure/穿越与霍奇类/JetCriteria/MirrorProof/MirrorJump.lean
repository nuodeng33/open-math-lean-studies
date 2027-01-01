import MirrorTrace

namespace Mirror
namespace Quintic

inductive Packet
  | A₁ | A₂ | B₁ | B₂
  deriving DecidableEq

inductive Action
  | fixed | invert | swap | complement | left | right
  deriving DecidableEq

open Packet
open Action

def word : Packet → List ℕ
  | A₁ => [2,2,2,3,1]
  | A₂ => [1,1,1,3,4]
  | B₁ => [2,3,3,1,1]
  | B₂ => [1,3,3,4,4]

def zeros (p : Packet) : List ℕ := (List.range 5).filter fun a =>
    (word p).all fun v => (a+v)%5 != 0

def poles (p : Packet) : List ℕ := (List.range 5).flatMap fun b =>
    List.replicate ((word p).count (5-b) - 1) b

def twist (p : Packet) := (2*(zeros p).sum)%5

def lower (p : Packet) := (zeros p).map fun a => (a+twist p)%5
def upper (p : Packet) := (poles p).map fun b => (10-b-twist p)%5

def label (l : List ℕ) : ℕ :=
  match l with
  | [a,b] => if (a+b)%5 == 0 then min a b else 5
  | _ => 5

abbrev Triple := ℕ × ℕ × ℕ

def table (p : Packet) : Triple := (label (lower p), 0, label (upper p))

def signatures : Packet → Triple
  | A₁ => (2,0,0)
  | A₂ => (1,0,0)
  | B₁ => (2,0,1)
  | B₂ => (1,0,2)

theorem spectra : table = signatures := by
  funext p
  cases p <;> decide

def move (s : Action) (w : Triple) : Triple :=
  let (x,y,z) := w
  match s with
  | fixed => (x,y,z)
  | invert => (z,y,x)
  | swap => (x,z,y)
  | complement => (y,x,z)
  | left => (y,z,x)
  | right => (z,x,y)

def mult : Packet → ℕ
  | A₁ | A₂ => 5*4
  | B₁ | B₂ => 5*6

def count (f : Packet → ℕ) := f A₁ + f A₂ + f B₁ + f B₂
def readings (s : Action) :=
  (if s = fixed then 1 else 0) +
    count fun p => count fun q =>
      if table p = move s (table q) then mult p * mult q else 0

def jumps : Action → ℕ
  | fixed => 2601
  | invert => 1800
  | swap => 800
  | _ => 0

theorem all_six (s : Action) : readings s = jumps s := by
  unfold readings
  rw [spectra]
  cases s <;> decide

end Quintic
end Mirror
