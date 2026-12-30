import KSFullGlobalBlockImage

namespace KSStrip
open CategoryTheory CategoryTheory.Limits
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOuter (Vertex)
open NineTable (Edge src dst)
universe u v
variable {C : Type u} [Category.{v} C] [Preadditive C] [HasShift C ℤ]
    [∀ n : ℤ, (shiftFunctor C n).Additive] {X : Vertex → C}

abbrev chain {P U V Q : C} (a : ShiftedHom P U (1:ℤ)) (b : ShiftedHom U Q (1:ℤ))
    (c : ShiftedHom P V (1:ℤ)) (d : ShiftedHom V Q (1:ℤ)) :=
  a.comp b (show (1:ℤ)+1=2 by decide) + c.comp d (show (1:ℤ)+1=2 by decide)=0

def complex (A : ∀ i j, ShiftedHom (X i) (X j) (1:ℤ)) :=
  ∀ i j, (∑ k, (A i k).comp (A k j) (show (1:ℤ)+1=2 by decide))=0

abbrev East (X : Vertex → C) := ∀ e : Edge, ShiftedHom (X (src e)) (X (dst e)) (1:ℤ)
abbrev West (X : Vertex → C) := ∀ e : Edge, ShiftedHom (X (dst e)) (X (src e)) (1:ℤ)

def onlyTwo (X : Vertex → C) (A : ∀ i j, ShiftedHom (X i) (X j) (1:ℤ)) (i j : Vertex) :=
  (∑ k, (A i k).comp (A k j) (show (1:ℤ)+1=2 by decide))=0

variable (s t : Edge → Vertex) (A : ∀ i j, ShiftedHom (X i) (X j) (1:ℤ))
    (support : ∀ i j, A i j ≠ 0 → ∃ e, s e=i ∧ t e=j)

include support in
theorem pairSum (i j r u : Vertex) (h : r≠u)
    (bounds : ∀ e f, s e=i → t f=j → t e=s f → t e=r ∨ t e=u)
    (v : chain (A i r) (A r j) (A i u) (A u j)) : onlyTwo X A i j := by
  let B := fun k => (A i k).comp (A k j) (show (1:ℤ)+1=2 by decide)
  have w : ∑ k∈({r,u} : Finset Vertex), B k=0 := by
    rw [Finset.sum_pair h]
    exact v
  change (∑ k, B k)=0
  rw [←w]
  symm
  apply Finset.sum_subset (Finset.subset_univ _)
  intro k _ e
  by_cases a : A i k=0
  · unfold B
    rw [a,ShiftedHom.zero_comp]
  by_cases b : A k j=0
  · unfold B
    rw [b,ShiftedHom.comp_zero]
  obtain ⟨m,e1,e2⟩ := support _ _ a
  obtain ⟨n,e3,e4⟩ := support _ _ b
  have q := bounds m n e1 e4 (e2.trans e3.symm)
  exfalso
  exact e (by simp only [Finset.mem_insert,Finset.mem_singleton];rwa [←e2])

include support in
theorem collapse (w : ∀ e f, t e=s f → onlyTwo X A (s e) (t f)) : complex A := by
  intro i j
  by_cases h : ∃ k, A i k≠0 ∧ A k j≠0
  · obtain ⟨k,a,b⟩ := h
    obtain ⟨m,rfl,u⟩ := support _ _ a
    obtain ⟨n,v,rfl⟩ := support _ _ b
    exact w m n (u.trans v.symm)
  apply Finset.sum_eq_zero
  intro k _
  by_cases a : A i k=0
  · rw [a,ShiftedHom.zero_comp]
  have b : A k j=0 := Classical.byContradiction fun t => h ⟨k,a,t⟩
  rw [b,ShiftedHom.comp_zero]

end
end KSStrip