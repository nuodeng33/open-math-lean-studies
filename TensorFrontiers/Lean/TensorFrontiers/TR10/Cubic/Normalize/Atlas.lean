module

public import TensorFrontiers.TR10.Cubic.Normalize.SparseDual
public import TensorFrontiers.TR10.Cubic.Normalize.Deletion
public import Mathlib.Logic.Equiv.Fin.Rotate
import Mathlib.Tactic.FinCases

/-! Local Boolean tests for oriented panels, spanning trees, and edge-link cycles. -/

@[expose] public section
set_option autoImplicit false
open Finset

namespace TensorFrontiers.TR10.Cubic.Normalize.Sparse

variable {κ δ γ α : Type}

/-- Indexing data for the four local vertices, the dual graph and the edge links.
The raw functions are total. All index consistency needed by the proof is checked. -/
structure Atlas (κ δ γ α : Type) where
  panels : κ → Fin 4 → δ
  pairs : κ → Fin 4 → Fin 4 → γ
  primal : γ → α × α
  left : γ → ℕ → α
  right : γ → ℕ → α
  root : κ
  starRoot : α → κ
  starParent : κ → Fin 4 → κ
  starDepth : κ → Fin 4 → ℕ

def fourAll (f : Fin 4 → Bool) : Bool := f 0 && f 1 && f 2 && f 3

def fourAny (f : Fin 4 → Bool) : Bool := f 0 || f 1 || f 2 || f 3

theorem fourAll_iff {f : Fin 4 → Bool} : fourAll f = true ↔ ∀ j, f j = true := by
  simp only [fourAll, Bool.and_eq_true]
  constructor
  · rintro ⟨⟨⟨h0,h1⟩,h2⟩,h3⟩ j
    fin_cases j <;> assumption
  exact fun h => ⟨⟨⟨h 0,h 1⟩,h 2⟩,h 3⟩

theorem fourAny_iff {f : Fin 4 → Bool} : fourAny f = true ↔ ∃ j, f j = true := by
  simp only [fourAny, Bool.or_eq_true]
  constructor
  · rintro (((h|h)|h)|h)
    · exact ⟨0,h⟩
    · exact ⟨1,h⟩
    · exact ⟨2,h⟩
    exact ⟨3,h⟩
  rintro ⟨j,h⟩
  fin_cases j <;> simp_all

def contains [DecidableEq α] (F : κ → Fin 4 → α) (t : κ) (i : α) : Bool :=
  fourAny fun j => decide (F t j = i)

def locate [DecidableEq α] (F : κ → Fin 4 → α) (t : κ) (i : α) : Fin 4 :=
  if F t 0 = i then 0 else if F t 1 = i then 1 else if F t 2 = i then 2 else 3

def links [DecidableEq κ] (G : Graph κ δ γ) (e : δ) (u v : κ) : Bool :=
  decide (G.ends e = (u,v) ∨ G.ends e = (v,u))

def adjacent [DecidableEq κ] (G : Graph κ δ γ) (D : Atlas κ δ γ α) (u v : κ) : Bool :=
  fourAny fun j => links G (D.panels u j) u v

variable [DecidableEq κ] [DecidableEq α]

def edgeOk (G : Graph κ δ γ) (F : κ → Fin 4 → α) (e : δ) : Bool :=
  let a := (G.ends e).1
  let b := (G.ends e).2
  decide (a ≠ b) && fourAny fun j =>
    fourAll fun k => decide (k = j) || contains F b (F a k)

def faceOk (G : Graph κ δ γ) (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (t : κ) (j : Fin 4) : Bool :=
  let e := G.ends (D.panels t j)
  (decide (e.1 = t) && !contains F e.2 (F t j)) ||
    (decide (e.2 = t) && !contains F e.1 (F t j))

def pairOk (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (t : κ) (j k : Fin 4) : Bool :=
  let e := D.primal (D.pairs t j k)
  decide (k ≤ j ∨ e = (F t j, F t k) ∨ e = (F t k, F t j))

def vertexOk (D : Atlas κ δ γ α) (F : κ → Fin 4 → α) (i : α) : Bool :=
  contains F (D.starRoot i) i

def starOk (G : Graph κ δ γ) (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (t : κ) (j : Fin 4) : Bool :=
  let i := F t j
  let u := D.starParent t (locate F t i)
  decide (t = D.starRoot i) ||
    (contains F u i && adjacent G D t u &&
      decide (D.starDepth u (locate F u i) < D.starDepth t (locate F t i)))

def tetraOk (G : Graph κ δ γ) (C : Plan κ δ γ) (D : Atlas κ δ γ α)
    (F : κ → Fin 4 → α) (t : κ) : Bool :=
  (decide (t = D.root) ||
    (decide (C.depth (C.parent t) < C.depth t) && adjacent G D t (C.parent t))) &&
  fourAll fun j => faceOk G D F t j && starOk G D F t j &&
    fourAll (pairOk D F t j)

def arc (G : Graph κ δ γ) (r : γ) (t : Fin (G.wheel r).length) : κ × κ :=
  dir G ((G.wheel r).get t)

def place (G : Graph κ δ γ) (r : γ) (u : κ) : ℕ :=
  (G.wheel r).findIdx fun a => decide ((dir G a).1 = u)

def visits (G : Graph κ δ γ) (r : γ) (u : κ) : Bool :=
  (G.wheel r).any fun a => decide ((dir G a).1 = u)

def arcOk (G : Graph κ δ γ) (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (r : γ) (t : Fin (G.wheel r).length) : Bool :=
  let f := (arc G r t).1
  let i := (D.primal r).1
  let j := (D.primal r).2
  let a := D.left r t
  let b := D.right r t
  let t' := finRotate _ t
  decide (place G r f = t.val ∧
    (arc G r t).2 = (arc G r t').1 ∧ D.right r t' = a ∧
    a ≠ b ∧ a ≠ i ∧ a ≠ j ∧ b ≠ i ∧ b ≠ j ∧
    contains F f i = true ∧ contains F f j = true ∧
    contains F f a = true ∧ contains F f b = true)

/-- Every tetrahedron containing the edge occurs in the wheel. It is sufficient
to inspect the incidence list of just the first endpoint. -/
def visitsAll (G : Graph κ δ γ) (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (inc : α → List κ) (r : γ) : Bool :=
  (inc (D.primal r).1).all fun u =>
    !contains F u (D.primal r).2 || visits G r u

def wheelOk (G : Graph κ δ γ) (D : Atlas κ δ γ α) (F : κ → Fin 4 → α)
    (inc : α → List κ) (r : γ) : Bool :=
  decide (0 < (G.wheel r).length ∧ (D.primal r).1 ≠ (D.primal r).2) &&
    visitsAll G D F inc r && (List.ofFn (arcOk G D F r)).all id

end TensorFrontiers.TR10.Cubic.Normalize.Sparse
