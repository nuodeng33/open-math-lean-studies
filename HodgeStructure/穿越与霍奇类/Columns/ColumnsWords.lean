import ColumnsPolynomial

namespace Columns

variable {m q j i b : ℕ} {u : List ℕ}

variable {R : Type*}
open Finset

variable {s : Finset R} {Cs : List (Col R)}

def Word : List (Col R) → Type
  | [] => Unit
  | c::cs => Fin c.n × Word cs

instance words : ∀ cs : List (Col R), Fintype (Word cs)
  | [] => inferInstanceAs (Fintype Unit)
  | c::cs => by
    letI : Fintype (Word cs) := words cs
    exact inferInstanceAs (Fintype (Fin c.n × Word cs))

def touches : (cs : List (Col R)) → Word cs → R → Prop
  | [], _, _ => False
  | c::cs, w, i => c.put i = w.1 ∨ touches cs w.2 i

def covered (cs : List (Col R)) (s : Finset R) (w : Word cs) : Prop :=
  ∀ i ∈ s, touches cs w i

theorem split_word (C : Col R) (s : Finset R) (x : Fin C.n)
    (w : Word Cs) : covered (C::Cs) s (x,w) ↔ covered Cs (rest C s x) w := by
  constructor
  · intro h i hi
    obtain ⟨h1,h2⟩ := mem_filter.mp hi
    have q := h i h1
    change C.put i = x ∨ touches Cs w i at q
    exact q.resolve_left h2
  · intro h i hi
    change C.put i = x ∨ touches Cs w i
    exact or_iff_not_imp_left.mpr (fun g => h _ (mem_filter.mpr ⟨hi,g⟩))

end Columns
