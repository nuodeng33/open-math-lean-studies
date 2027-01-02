module

public import LogRank.AmberWords

/-! Recover a marked word from its old word, its unique label and one bounded index. -/

@[expose] public section
set_option autoImplicit false
noncomputable section
namespace LogRank.Amber

open Finset Matrix Jet Compression Square Square.Fast Square.Fast.Sobolev
open scoped Classical
variable {Z I : Type} {d : ℕ}

def insertMark (i : I) (n : ℕ) (l : List Z) : List (Z ⊕ I) :=
  ((l.take n).map (old Z I)) ++ Sum.inr i :: ((l.drop n).map (old Z I))

private theorem position (l : List (Z ⊕ I)) (i : I) (hi : l.filterMap getI = [i]) :
    ∃ n, n ≤ l.length ∧ insertMark i n (l.filterMap getZ) = l := by
  induction l with
  | nil => simp at hi
  | cons x l ih =>
    cases x with
    | inl z =>
      obtain ⟨n,hn,he⟩ := ih hi
      refine ⟨n+1, Nat.succ_le_succ hn, ?_⟩
      change Sum.inl z :: insertMark i n (l.filterMap getZ) = _
      rw [he]
    | inr j =>
      change j :: l.filterMap getI = [i] at hi
      obtain ⟨rfl,h⟩ := List.cons.inj hi
      refine ⟨0,Nat.zero_le _,?_⟩
      change Sum.inr _ :: (l.filterMap getZ).map (old Z I) = _
      rw [only_old _ h]

def build (j : Fin (d+1)) (i : I) (b : Key Z d) : Key (Z ⊕ I) d :=
  if h : (insertMark i j.val b.val).length ≤ d then ⟨_,h⟩ else empty (Z ⊕ I) d

theorem restore (a : Key (Z ⊕ I) d) {i : I} (hi : labels a = [i]) :
    ∃ j : Fin (d+1), build j i (strip a) = a := by
  obtain ⟨n,hn,he⟩ := position a.val i hi
  let j : Fin (d+1) := ⟨n,Nat.lt_succ_of_le (hn.trans a.property)⟩
  have hh : insertMark i j.val (strip a).val = a.val := he
  have hl : (insertMark i j.val (strip a).val).length ≤ d := hh.symm ▸ a.property
  exact ⟨j,by rw [build,dite_eq_left hl]; exact Subtype.ext hh⟩

end LogRank.Amber
