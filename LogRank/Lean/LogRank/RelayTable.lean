module

public import LogRank.RelayReturn

/-! Independent labels in the word. The public maps act on the side holding the position and the tuple. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Relay

open Finset Matrix LogRankConjecture
open scoped Classical
variable {X Y Z A B I J U V : Type} {q b t n r k h d c m : ℕ}


abbrev Picks (t q : ℕ) (Y : Type) := Fin t → Fin q × Y
abbrev Input (t q : ℕ) (X : Type) := Fin t × (Fin q → X)

def table (t q : ℕ) (f : X → Y → Bool) (θ : Picks t q Y) (x : Input t q X) :=
  f (x.2 (θ x.1).1) (θ x.1).2

def Includes (f : X → Y → Bool) (M : A → B → Bool) (l : Picks t q Y → A)
    (e : Input t q X → B) := ∀ θ z, M (l θ) (e z) = table t q f θ z

def relabel (v : V → Y) (p : Picks t q V) : Picks t q Y := fun j => ((p j).1,v (p j).2)
def pack (e : Input t q X → B) (u : U → X) (j : Fin t) (x : Fin q → U) := e (j,u ∘ x)

variable {f : X → Y → Bool} {M : A → B → Bool}
  {l : Picks t q Y → A} {e : Input t q X → B}
  {T : I → B → B} {u : U → X} {v : V → Y}

theorem Includes.read (he : Includes f M l e) {p : Picks t q V} {j : Fin t}
    {i : Fin q} {y : V} (hp : p j = (i,y)) {w : Fin q → U} {x : U} (hw : w i = x) :
    M (l (relabel v p)) (pack e u j w) = f (u x) (v y) := by
  rw [pack,he]
  simp [table,relabel,hp,hw]

theorem in_proj {D : Finset (Fin n → X)} {j : Fin n} {x : X}
    (h : x ∈ proj D j) : ∃ w ∈ D, w j = x := mem_image.mp h

theorem witnesses [Fintype V] {D : Finset (Picks t q V)} {j : Fin t} {i : Fin q}
    (y : choices (proj D j) i) :
    ∃ p ∈ D, p j = (i,y.val) :=
  in_proj (mem_filter.mp y.property).2

theorem correct (he : Includes f M l e) (i : I) (s : Bool)
    (hc : Computes (Translates.change (T i) M) c)
    {P : Finset U} {Q : Finset V} {j : Fin t} {d : Fin q}
    (p : Q → Picks t q V) (hp : ∀ y, p y j = (d,y.val))
    (w : P → Fin q → U) (hw : ∀ x, w x d = x.val)
    (hs : ∀ x y, M (l (relabel v (p y))) (T i (pack e u j (w x))) = s) :
    Computes (fun (x : P) (y : Q) => f (u x) (v y)) c := by
  have ht := Periods.post (hc.swap.pullInputs (fun x => pack e u j (w x))
    (fun y => l (relabel v (p y)))) s
  have hh (x : P) (y : Q) : M (l (relabel v (p y))) (pack e u j (w x)) =
      f (u x) (v y) := he.read (hp _) (hw _)
  simpa only [Function.swap,Translates.change,hs,hh,Bool.xor_assoc,Bool.xor_self,
    Bool.xor_false] using ht

end LogRank.Relay
