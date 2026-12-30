import KSFullUnaryLetters

namespace KSUnary
open Filter Topology
open scoped Matrix Manifold ContDiff
noncomputable section

open KSKoszul
open KSPlane (Δ)
variable {M : Type} [AddCommGroup M]
variable {N P : Type} [AddCommGroup N] [AddCommGroup P]
variable {R : Type} [CommRing R] [Module R P]

structure Coupling (E : Pair M) (F : Pair N) (T : Action P) (f g : R × R) where
  W : M →+ N →+ P
  motion : ∀ u x y, T.move u (W x y) = W (E.move u x) (F.move u y)
  first : ∀ x y, W (E.l x) y = f.1 • W x y
  second : ∀ x y, W (E.r x) y = f.2 • W x y
  third : ∀ x y, W x (F.l y) = g.1 • W x y
  fourth : ∀ x y, W x (F.r y) = g.2 • W x y

def length (i j : Fin 4) := horizontal i + horizontal j

theorem total (i j : Fin 4) : length i j + (wt i + wt j) = 4 := by
  rw [length,add_add_add_comm,sumTwo,sumTwo]

def signed (i j : Fin 4) (w : P) :=
  if (wt i + wt j) % 2 = 0 then w else -w

def twist (i j : Fin 4) (w : P) :=
  if horizontal i * horizontal j % 2 = 0 then w else -w

namespace Coupling
variable {E : Pair M} {F : Pair N} {T : Action P} {f g : R × R}
  (C : Coupling E F T f g) (x : Arrow E) (y : Arrow F)

def entry (i j : Fin 4) (s : Word) : P :=
  twist i j (cup C.W (horizontal i) (x.letter i) (y.letter j) s)

def value (s : Word) : Both P := fun i j => C.entry x y i j s

theorem focus (i j : Fin 4) : order (length i j) (C.entry x y i j) := by
  intro a b h
  rw [entry,entry,depends C.W (x.focus i) (y.focus j) a b h]

theorem transport (i j : Fin 4) : T.equivariant (C.entry x y i j) := by
  intro a s
  have e : advance (horizontal i) (addAll a s) = addAll a (advance (horizontal i) s) := rfl
  rw [entry,entry,cup,cup,e,x.equivariance i,y.equivariance j]
  unfold twist
  split
  · exact (C.motion _ _ _).symm
  rw [map_neg,C.motion]

theorem step (i j : Fin 4) (s : Word) :
    delta (length i j) (C.entry x y i j) s =
      twist i j (C.W (delta (horizontal i) (x.letter i) s)
        (y.letter j (advance (horizontal i+1) s)) +
        (-1:ℤ)^(horizontal i) • C.W (x.letter i s)
          (delta (horizontal j) (y.letter j) (advance (horizontal i) s))) := by
  have e := leibniz (q:=horizontal j) C.W (x.focus i) (y.letter j) s
  by_cases k : horizontal i * horizontal j % 2 = 0
  · have q : C.entry x y i j = cup C.W (horizontal i) (x.letter i) (y.letter j) := by
      funext u
      rw [entry,twist,ite_eq_left k]
    rw [q,length,e,twist,ite_eq_left k]
  have q : C.entry x y i j = -(cup C.W (horizontal i) (x.letter i) (y.letter j)) := by
    funext u
    rw [entry,twist,ite_eq_right k]
    rfl
  rw [q,deltaNeg,length,e,twist,ite_eq_right k]

end Coupling

end
end KSUnary