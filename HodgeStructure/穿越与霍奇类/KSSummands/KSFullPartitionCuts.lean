import KSFullOnePartGlued

namespace KSPartition
open CategoryTheory CategoryTheory.Limits KSAperture
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped Classical KSOctet KSRealStalk KSSlit
open HomologicalComplex
open KSRectangular (Total)
variable {I : Type} [Fintype I]

/-- A finite closed decomposition of a subset of the actual product of tori. -/
structure Sections (I : Type) where
  S : I → Set space
  closed : ∀ i, IsClosed (S i)
  unique : ∀ i j p, p ∈ S i → p ∈ S j → i=j

variable (a : Sections I) (X : Total) {p : space}

def region (i : I) : Domain :=
  ⟨(⋃ j : {j // j≠i}, a.S j.val)ᶜ, (isClosed_iUnion_of_finite (fun j : {j // j≠i} => a.closed j.val)).isOpen_compl⟩

theorem contains (i : I) (h : p ∈ a.S i) : p ∈ region a i := by
  intro t
  obtain ⟨j,m⟩ := Set.mem_iUnion.mp t
  exact j.property (a.unique _ _ p m h)

theorem elsewhere (i j : I) (h : p ∈ a.S i) (e : j≠i) : p ∉ region a j :=
  fun t => t (Set.mem_iUnion.mpr ⟨⟨i,Ne.symm e⟩,h⟩)

theorem allOutside (h : ∀ i, p ∉ a.S i) (j : I) : p ∈ region a j :=
  fun t => by
    obtain ⟨i,m⟩ := Set.mem_iUnion.mp t
    exact h _ m

def parts (i : I) := KSAperture.cut (region a i) X
def addIn (i : I) : parts a X i ⟶ X := inclusion (region a i) X

scoped instance sums : HasFiniteBiproducts Total :=
  HasFiniteBiproducts.of_hasFiniteProducts

def assemble : (⨁ parts a X) ⟶ X := biproduct.desc (addIn a X)

def supported : Prop :=
  ∀ p, (∀ i, p ∉ a.S i) → ∀ n, ((mapped p).obj X).ExactAt n

end
end KSPartition