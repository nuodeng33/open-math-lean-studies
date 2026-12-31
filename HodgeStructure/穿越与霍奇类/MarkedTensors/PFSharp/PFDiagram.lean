import PFReads
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic

namespace PFDiagram
open Finset Equiv

variable {I M Q : Type} [Fintype I]
    [AddCommGroup M] [AddCommGroup Q]

/-- Arbitrary integral or divisible coefficients, recovered from the highest
    remaining number of edges. -/
structure Layers (I M Q : Type) [Fintype I] [AddCommGroup M] [AddCommGroup Q]
    (H : AddSubgroup Q) where
  level : I → ℕ
  row : I → M →+ Q
  read : I → Q →+ M
  null : ∀ i x, x ∈ H → read i x = 0
  hit : ∀ i x, read i (row i x)=x
  off : ∀ i j, i≠j → level j ≤ level i → ∀ x, read i (row j x)=0

variable {H : AddSubgroup Q} (T : Layers I M Q H)

def total (a : I → M) : Q := ∑ i, T.row i (a i)

theorem higher (a : I → M) (i : I)
    (h : ∀ j, T.level i < T.level j → a j=0) :
    T.read i (total T a) = a i := by
  unfold total
  rw [map_sum, Finset.sum_eq_single i,T.hit]
  · intro j _ ji
    rcases le_or_gt (T.level j) (T.level i) with low | high
    · exact T.off i j (Ne.symm ji) low (a j)
    · rw [h j high,map_zero,map_zero]
  · simp

theorem recover (a : I → M) :
    total T a ∈ H ↔ a=0 := by
  classical
  constructor
  · intro hv
    by_contra hn
    let S := Finset.univ.filter (fun i => a i≠0)
    have ne : S.Nonempty := by
      by_contra no
      apply hn
      funext i
      by_contra hi
      exact no ⟨i,Finset.mem_filter.mpr ⟨mem_univ _,hi⟩⟩
    obtain ⟨i,hi,max⟩ := Finset.exists_max_image S T.level ne
    have top (j : I) (high : T.level i<T.level j) : a j=0 := by
      by_contra n
      exact (not_le_of_gt high) (max j (Finset.mem_filter.mpr ⟨mem_univ _,n⟩))
    have hh := T.null i _ hv
    rw [higher T a i top] at hh
    exact (Finset.mem_filter.mp hi).2 hh
  · rintro rfl
    simp [total]

variable {α K V : Type} [Finite α] [DecidableEq α] [Nonempty K] [AddCommGroup V]

/-- After the independent edge-pair probes only the constant two-torsion
    input can survive. The flag reads its first entry; taking the flag zero
    models the case where this entry is already realized. -/
theorem combine (d : ℤ) (z : α) (lead : PFStar.Table α K V →+ Q)
    (flag : V →+ V) (period : Q →+ V)
    (pH : ∀ t, t ∈ H → period t=0)
    (pLow : ∀ a, period (total T a)=0)
    (pTop : ∀ c : PFStar.Input K V, c+c=0 →
        period (lead (PFStar.constant c))=flag c.1)
    (construct : ∀ c : PFStar.Input K V, c+c=0 → flag c.1=0 →
        lead (PFStar.constant c) ∈ H)
    (x : PFStar.Table α K V) (a : I → M)
    (f : PFStar.fixedPair x)
    (detect : lead x + total T a ∈ H → PFStar.adjacent d z x) :
    lead x + total T a ∈ H ↔
      a=0 ∧ ∃ c : PFStar.Input K V, c+c=0 ∧ x=PFStar.constant c ∧ flag c.1=0 := by
  constructor
  · intro h
    obtain ⟨c,cc,rfl⟩ := (PFStar.adjacentCriterion d z x f).mp (detect h)
    have e := pH _ h
    rw [map_add,pLow,pTop _ cc,add_zero] at e
    have r := H.sub_mem h (construct c cc e)
    rw [add_sub_cancel_left] at r
    exact ⟨(recover T a).mp r,c,cc,rfl,e⟩
  · rintro ⟨rfl,c,cc,rfl,v⟩
    exact H.add_mem (construct c cc v) ((recover T 0).mpr rfl)

end PFDiagram
