import CircuitCompare

/-! Expand the actual product of one-slot and two-slot tests.
The ordinary edge is normalized with a minus sign before reduction. -/

namespace CircuitLabels
open Finset
noncomputable section

variable {I R : Type*} [LinearOrder I] [CommRing R]

def fiber (S : Finset I) (i : I) : R := if i ∈ S then 0 else 1

def label (S : Finset I) (q : I → I → R) (i j : I) : R :=
  if i ∈ S then q i j else 0

def directed (S : Finset I) (q : I → I → R) (i j : I) :=
  fiber S i * label S q j i + label S q i j * fiber S j

theorem directed_sym (S : Finset I) (q : I → I → R) (i j : I) :
    directed S q i j = directed S q j i := by
  unfold directed
  rw [mul_comm (fiber S i),mul_comm (label S q i j),add_comm]

def localTerm (S : Finset I) (q : I → I → R) (m : Row I) (i : I) : R :=
  if m.1 i = i then
    if i ∈ m.2 then label S q i i else fiber S i
  else if i < m.1 i then directed S q i (m.1 i) else 1

variable [Fintype I]

def raw (S : Finset I) (q : I → I → R) (m : Row I) := ∏ i, localTerm S q m i

theorem nonzero_term {S : Finset I} {q : I → I → R} {m : Row I}
    (hn : raw S q m ≠ 0) (i : I) : localTerm S q m i ≠ 0 :=
  fun eq => hn (prod_eq_zero (mem_univ i) eq)

theorem nonzero_edge {S : Finset I} {q : I → I → R} {m : Row I}
    (hv : Valid m) (hn : raw S q m ≠ 0) {i : I} (ne : m.1 i ≠ i) :
    directed S q i (m.1 i) ≠ 0 := by
  rcases lt_or_gt_of_ne ne with lt|lt
  · have h := nonzero_term hn (m.1 i)
    rw [directed_sym]
    simpa [localTerm,hv.1 i,Ne.symm ne,lt] using h
  · simpa [localTerm,ne,lt] using nonzero_term hn i

theorem nonzero_hit {S : Finset I} {q : I → I → R} {m : Row I}
    (hv : Valid m) (hn : raw S q m ≠ 0) : Hit m S := by
  refine ⟨hv,?_,?_⟩
  · intro i he
    have h := nonzero_term hn i
    by_cases hi : i ∈ S <;> by_cases hu : i ∈ m.2 <;>
      simp [localTerm,he,hi,hu,fiber,label] at h ⊢
  · intro i ne
    have h := nonzero_edge hv hn ne
    by_cases hi : i ∈ S <;> by_cases hj : m.1 i ∈ S <;>
      simp [directed,hi,hj,fiber,label] at h ⊢

def incoming (S : Finset I) (q : I → I → R) (m : Row I) (i : I) : R :=
  if i ∈ S then q i (m.1 i) else 1

omit [Fintype I] in
theorem factorize {S : Finset I} {m : Row I} (h : Hit m S)
    (q : I → I → R) (i : I) :
    localTerm S q m i =
      (if i ≤ m.1 i then incoming S q m i else 1) *
      (if i < m.1 i then incoming S q m (m.1 i) else 1) := by
  by_cases he : m.1 i = i
  · have he' := h.2.1 i he
    by_cases hi : i ∈ S
    · simp [localTerm,he,incoming,hi,he'.mp hi,label]
    · have no : i ∉ m.2 := mt he'.mpr hi
      simp [localTerm,he,incoming,hi,no,fiber]
  rcases lt_or_gt_of_ne he with lt|lt
  · simp [localTerm,he,lt.not_ge,lt.asymm]
  · have hd := h.2.2 i he
    by_cases hi : i ∈ S
    · simp [localTerm,he,lt,lt.le,incoming,directed,fiber,label,hi,hd.mp hi]
    · have hj : m.1 i ∈ S := by
        by_contra no
        exact hi (hd.mpr no)
      simp [localTerm,he,lt,lt.le,incoming,directed,fiber,label,hi,hj,h.1.1 i]

end
end CircuitLabels
