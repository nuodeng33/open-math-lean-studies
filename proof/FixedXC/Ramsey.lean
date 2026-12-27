module

public import FixedXC.RamseyBound
public import Mathlib.Data.Fintype.Prod

/-!
Simultaneous homogeneous selection for tuples of lengths r and r+2
using a single finite Ramsey bound. Two extra indices at the right
complete any shorter tuple to one of the longer tuples.
-/

@[expose] public section

set_option autoImplicit false

namespace FixedXC

/-- Any sufficiently long sequence has a subsequence homogeneous for all
increasing tuples of a given arity under an arbitrary finite colouring. -/
theorem finite_ramsey (k n : ℕ) (C : Type*) [Fintype C] [Nonempty C] :
    ∃ N : ℕ, ∀ m ≥ N, ∀ c : (Fin k ↪o Fin m) → C,
      ∃ e : Fin n ↪o Fin m, ∀ i j : Fin k ↪o Fin n, c (i.trans e) = c (j.trans e) := by
  exact ⟨Ramsey.bound n (Fintype.card C) k, fun _ h f ↦ Ramsey.explicit h f⟩

namespace Ramsey

variable {r n N : ℕ}

/-- Regard the ordered rows as an initial segment with two spare positions. -/
def front (n : ℕ) : Fin n ↪o Fin (n+2) := Fin.castLEOrderEmb (by omega)

private def fill (e : Fin r ↪o Fin n) (i : Fin (r+2)) : Fin (n+2) :=
  if h : i.val < r then front n (e ⟨i.val, h⟩) else ⟨n + (i.val-r), by omega⟩

private def pad (e : Fin r ↪o Fin n) : Fin (r+2) ↪o Fin (n+2) :=
  OrderEmbedding.ofStrictMono (fill e) (by
    intro i j hij
    simp only [fill]
    split_ifs with hi hj hj
    · exact (front n).strictMono (e.strictMono hij)
    · change (e ⟨i.val, hi⟩).val < n + (j.val - r)
      exact lt_of_lt_of_le (e ⟨i.val, hi⟩).isLt (Nat.le_add_right n _)
    · omega
    · simp only [Fin.mk_lt_mk]
      omega)

private theorem front_pad (e : Fin r ↪o Fin n) :
    (front r).trans (pad e) = e.trans (front n) := by
  ext i
  change (fill e (front r i)).val = _
  simp [fill, front]

/-- Homogenize two arities while paying for just one application of Ramsey. -/
theorem joint {C D : Type*} [Fintype C] [Fintype D] [Nonempty C] [Nonempty D]
    (hN : bound (n+2) (Fintype.card (C × D)) (r+2) ≤ N)
    (c : (Fin r ↪o Fin N) → C) (d : (Fin (r+2) ↪o Fin N) → D) :
    ∃ e : Fin n ↪o Fin N,
      (∀ i j : Fin r ↪o Fin n, c (i.trans e) = c (j.trans e)) ∧
      (∀ i j : Fin (r+2) ↪o Fin n, d (i.trans e) = d (j.trans e)) := by
  obtain ⟨v, hv⟩ := explicit hN (fun t ↦ (c ((front r).trans t), d t))
  refine ⟨(front n).trans v, ?_, fun i j ↦ congrArg Prod.snd
    (hv (i.trans (front n)) (j.trans (front n)))⟩
  intro i j
  have h := congrArg Prod.fst (hv (pad i) (pad j))
  change c (((front r).trans (pad i)).trans v) =
    c (((front r).trans (pad j)).trans v) at h
  rw [front_pad, front_pad] at h
  exact h

end Ramsey

end FixedXC
