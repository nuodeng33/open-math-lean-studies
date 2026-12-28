module

public import LogRank.LookupCounting

/-! A symbol contains a partial sum and the next word bit.
Checking the initial condition and every adjacent pair of symbols
forces a globally valid computation. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Literals

open Finset Profile
variable {X Y : Type} {f : X → Y → Bool} {b : Bool}
  {m n d k r h : ℕ}

variable {G : Type} [AddCommGroup G] {l q t : ℕ}

variable {a : Fin l → Fin t → G}

abbrev Index (l t : ℕ) := Fin l × Fin (t+1)
abbrev Symbol (G : Type) := G × Bool

def letter (y : Word t) (s : Fin (t+1)) :=
  if h : s.val < t then y ⟨s.val,h⟩ else false

def partialSum (x : Fin t → G) (y : Word t) (s : Fin (t+1)) :=
  ∑ j ∈ univ.filter (fun i : Fin t => i.val < s.val), contribution y x j

def nextSum (x : Fin t → G) (s : Fin t) (p : Symbol G) := p.1 + if p.2 then x s else 0

def recordAt (a : Fin l → Fin t → G) (p : Index l t) (y : Word t) : Symbol G :=
  (partialSum (a p.1) y p.2,letter y p.2)

theorem index_zero (i : Fin l) (y : Word t) :
    (recordAt a (i,0) y).1 = 0 := by simp [recordAt,partialSum]

theorem index_advance (i : Fin l) (s : Fin t) (y : Word t) :
    (recordAt a (i,s.succ) y).1 = nextSum (a i) s (recordAt a (i,s.castSucc) y) := by
  have he : univ.filter (fun j : Fin t => j.val < s.succ.val) =
      insert s (univ.filter (fun j : Fin t => j.val < s.val)) := by
    ext j
    simp [← Fin.val_inj]
    omega
  simp only [recordAt,nextSum,partialSum,he,Fin.val_castSucc,letter,dite_eq_left s.isLt]
  rw [sum_insert (by simp),add_comm]
  rfl

theorem index_final (i : Fin l) (y : Word t) :
    (recordAt a (i,Fin.last t) y).1 = stamp (a i) y := by
  have ht : univ.filter (fun j : Fin t => j.val < (Fin.last t).val) = univ :=
    filter_true_of_mem (fun j _ => j.isLt)
  simp only [recordAt,partialSum,ht,stamp]

theorem share {I Q Z : Type} {p : I → Q} {A : I → Y → Q} {i j : I}
    (h : CompatibleWith A p) (D E : Q → Z) (he : ∀ y, D (A i y) = E (A j y)) :
    D (p i) = E (p j) := by
  classical
  have ht := h i j (fun v => decide (D v = E (p j))) (fun v => decide (E v = E (p j)))
    (fun y => by rw [he y])
  simpa using ht

theorem self_check {I Q Z : Type} {p : I → Q} {A : I → Y → Q} {i : I}
    (h : CompatibleWith A p) (D : Q → Z) (z : Z) (he : ∀ y, D (A i y) = z) :
    D (p i) = z := share h (j := i) D (fun _ => z) he

end LogRank.Literals
