module

public import StructureCompetition.PencilSelection.Peaks

/-!
# The fifth gate has degree twenty or twenty-four

PAIR-OBSTRUCTION.md §1. Enumerate sums of degrees that occur
in the same prefix. In particular, an eight cannot coexist with
an independent cubic among the first three gates.
-/

@[expose] public section
namespace StructureCompetition.PencilSelection
open Polynomial Submodule Module Filter Topology
open scoped Polynomial
noncomputable section

variable {V : Reg}

theorem FastFour.pattern (S : FastFour V) :
    (S.L.height = 3 ∨ S.L.height = 4) ∧
    (S.H.height = 5 ∨ S.H.height = 6 ∨ S.H.height = 8) ∧
    (S.H.height = 8 → S.L.height = 4) ∧
    (S.T.height = 10 ∨ S.T.height = 12 ∨ S.T.height = 16) ∧
    (S.T.height = 16 → S.H.height = 8) := by
  have hl : 2 < S.L.height := S.L.rise
  have hx := S.L.max
  have hy := S.H.max
  have hz := S.T.max
  have ht := S.large
  have h₁ := S.L.degrees S.H.left
  have h₂ := S.L.degrees S.H.right
  have h₃ := S.H.sum
  have line {f : ℝ[X]} (hf : f ∈ S.third) :
      f.natDegree ≤ 2 ∨ f.natDegree = S.L.height ∨ f.natDegree = S.H.height := by
    rcases S.H.drop hf with hs|hs
    · exact (S.L.degrees hs).imp_right Or.inl
    exact Or.inr (Or.inr hs)
  have hk : (S.H.height = 5 ∨ S.H.height = 6 ∨ S.H.height = 8) ∧
      (S.H.height = 8 → S.L.height = 4) := by omega
  have h₄ := line S.T.left
  have h₅ := line S.T.right
  have h₆ := S.T.sum
  exact ⟨by omega,hk.1,hk.2,by omega,by omega⟩

theorem FastFour.bound (S : FastFour V) : bounded V 16 := by
  have h := S.pattern
  exact bounded_mono S.T.bound (by omega)

theorem FastFour.spectrum (S : FastFour V) {p : ℝ[X]} (hp : p ∈ V) :
    p.natDegree ≤ 2 ∨ p.natDegree = S.L.height ∨ p.natDegree = S.H.height ∨
    p.natDegree = S.T.height := by
  rcases S.T.drop hp with h|h
  · rcases S.H.drop h with e|e
    · exact (S.L.degrees e).imp_right Or.inl
    exact Or.inr (Or.inr (Or.inl e))
  exact Or.inr (Or.inr (Or.inr h))

def DegreeSplit (i j a b : ℕ) := (i=a ∧ j=b) ∨ (i=b ∧ j=a)

def FastFour.twenty (S : FastFour V) (i j : ℕ) : Prop :=
  (S.T.height = 10 ∧ i = 10 ∧ j = 10) ∨
  (S.T.height = 12 ∧ S.H.height = 8 ∧ DegreeSplit i j 12 8) ∨
  (S.T.height = 16 ∧ DegreeSplit i j 16 4)

def FastFour.twentyFour (S : FastFour V) (i j : ℕ) : Prop :=
  (S.T.height = 12 ∧ i = 12 ∧ j = 12) ∨
  (S.T.height = 16 ∧ DegreeSplit i j 16 8)

theorem FastFour.product (S : FastFour V) {p q : ℝ[X]} (hp : p ∈ V) (hq : q ∈ V)
    (hl : 20 ≤ (p*q).natDegree) (hu : (p*q).natDegree ≤ 24) :
    ((p*q).natDegree = 20 ∧ S.twenty p.natDegree q.natDegree) ∨
      ((p*q).natDegree = 24 ∧ S.twentyFour p.natDegree q.natDegree) := by
  obtain ⟨ha,hb,h8,hc,h16⟩ := S.pattern
  have hp' := S.T.degrees hp
  have hq' := S.T.degrees hq
  have hd := product_natDegree (lt_of_lt_of_le (by decide : 0 < 20) hl)
  rcases hc with ht|ht|ht
  · exact Or.inl ⟨by omega,Or.inl ⟨ht,by omega,by omega⟩⟩
  · by_cases hh : (p*q).natDegree = 24
    · exact Or.inr ⟨hh,Or.inl ⟨ht,by omega,by omega⟩⟩
    exact Or.inl ⟨by omega,Or.inr (Or.inl ⟨ht,by omega,by unfold DegreeSplit; omega⟩)⟩
  have hm := h16 ht
  have hk := h8 hm
  have possible {f : ℝ[X]} (hf : f ∈ V) :
      f.natDegree ≤ 2 ∨ f.natDegree = 4 ∨ f.natDegree = 8 ∨ f.natDegree = 16 := by
    simpa only [hm,hk,ht] using S.spectrum hf
  have hlp := possible hp
  have hlq := possible hq
  by_cases hh : (p*q).natDegree = 24
  · exact Or.inr ⟨hh,Or.inr ⟨ht,by unfold DegreeSplit; omega⟩⟩
  exact Or.inl ⟨by omega,Or.inr (Or.inr ⟨ht,by unfold DegreeSplit; omega⟩)⟩

end
end StructureCompetition.PencilSelection
