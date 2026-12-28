module

public import StructureCompetition.SignedGluing.FiveGuard

/-!
# Coordinates modulo the six old readouts

FIVE-JOINT.md §2. Existence follows from the full square-space
decomposition. Independence uses the eleven observers of the constant
moving flag, specialized at its original prefix.
-/

@[expose] public section
namespace StructureCompetition.SignedGluing
open Polynomial Submodule Module Filter Topology
open StructureCompetition.PencilSelection
open scoped Polynomial
noncomputable section

def quotientValue (P : Prefix) (a : Quad) (m : Rows) :=
  P.T^2+P.T*P.operand a+P.rows m

def QuotientAt (P : Prefix) (f : ℝ[X]) (a : Quad) (m : Rows) :=
  f-quotientValue P a m ∈ P.V

variable {P : Prefix} {f g : ℝ[X]} {a b : Quad} {m n : Rows}

theorem WeakPoint.coords (h : WeakPoint P f g) :
    ∃ a m, QuotientAt P f a m := by
  obtain ⟨A,hA,B,hB,ha⟩ := head_24 P h.square h.monic h.degree
  obtain ⟨Y,M,hy⟩ := head_refine P hA hB
  refine ⟨Y,M,?_⟩
  rw [QuotientAt,quotientValue,← ha,add_assoc,add_assoc (P.T^2),add_sub_add_left_eq_sub]
  exact hy

theorem QuotientAt.read (h : QuotientAt P f a m) {l : Observers}
    (hl : Scans P (reference P) l) : observe l f = memberReadings 1 a m := by
  refine (hl.eq ?_).trans (hl.member 1 a m)
  rw [reference_v,map_one,one_mul]
  exact h

theorem QuotientAt.unique (h : QuotientAt P f a m) (h' : QuotientAt P f b n)
    (hh : P.h ≠ 0) : a=b ∧ m=n := by
  obtain ⟨_,_,hl⟩ := (reference_along P).observers hh
  have he := (h.read hl.limit).symm.trans (h'.read hl.limit)
  cases a; cases b; cases m; cases n
  simp only [memberReadings,FullTrace.mk.injEq,Trace.mk.injEq,Quad.mk.injEq,
    Rows.mk.injEq,true_and] at he ⊢
  tauto

end
end StructureCompetition.SignedGluing
