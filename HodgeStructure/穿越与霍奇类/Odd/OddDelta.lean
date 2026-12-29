import Mathlib.Basic.Real.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Data.Fintype.Basic
import Mathlib.Data.Fintype.Card

noncomputable section
namespace OddCube
variable {V W : Type}

abbrev Co (V : Type) := List V → Bool

def front (v : V) (f : Co V) : Co V := fun l => f (v::l)
def mix (f g : Co V) : Co V := fun l => f l ^^ g l
def pull (F : V → W) (f : Co W) : Co V := fun l => f (l.map F)
def turn (A : V → V) (f : Co V) : Co V := mix f (pull A f)

def delta (f : Co V) : Co V
  | [] => false
  | a :: l => f l ^^ delta (front a f) l

theorem cancellation (x y : Bool) : (x ^^ (x ^^ y)) = y := by
  rw [← Bool.xor_assoc, Bool.xor_self, Bool.false_xor]

theorem delta_mix (f g : Co V) (l : List V) :
    delta (mix f g) l = (delta f l ^^ delta g l) := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    change ((f l ^^ g l) ^^ delta (mix (front a f) (front a g)) l) = _
    rw [ih,delta,delta]
    exact (show ∀ x y z t : Bool, ((x ^^ y) ^^ (z ^^ t)) = ((x ^^ z) ^^ (y ^^ t))
      by decide) _ _ _ _

theorem delta_pull (F : V → W) (f : Co W) (l : List V) :
    delta (pull F f) l = delta f (l.map F) := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    change (f (l.map F) ^^ delta (pull F (front (F a) f)) l) = _
    rw [ih]
    rfl

theorem twice (f : Co V) (l : List V) : delta (delta f) l = false := by
  induction l generalizing f with
  | nil => rfl
  | cons a l ih =>
    have h : front a (delta f) = mix f (delta (front a f)) := by rfl
    rw [delta,h,delta_mix]
    simp [ih]

theorem commute (A : V → V) (f : Co V) (l : List V) :
    delta (turn A f) l = turn A (delta f) l := by
  rw [turn,delta_mix,delta_pull]
  rfl

theorem turn_turn {A : V → V} (ha : Function.Involutive A)
    (f : Co V) (l : List V) : turn A (turn A f) l = false := by
  have h : A ∘ A = id := funext ha
  simp [turn,mix,pull,List.map_map,h,Bool.xor_comm]

theorem dLocal {f g : Co V} {l : List V}
    (h : ∀ s : List V, (∀ x ∈ s, x ∈ l) → f s = g s) :
    delta f l = delta g l := by
  induction l generalizing f g with
  | nil => rfl
  | cons a l ih =>
    rw [delta,delta,h l (fun x hx => List.mem_cons_of_mem _ hx)]
    congr 1
    apply ih
    intro s hs
    apply h
    simp only [List.mem_cons]
    exact fun x hx => hx.imp_right (hs _)

end OddCube
