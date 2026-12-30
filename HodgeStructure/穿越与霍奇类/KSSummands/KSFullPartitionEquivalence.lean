import KSFullPartitionCuts

namespace KSPartition
open CategoryTheory CategoryTheory.Limits KSAperture
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open scoped Classical KSOctet KSRealStalk KSSlit
open HomologicalComplex
open KSRectangular (Total)
variable {I : Type} [Fintype I]

variable (a : Sections I) (X : Total) {p : space}

abbrev H (p : space) (n : ℤ) :=
  mapped p ⋙ HomologicalComplex.homologyFunctor _ (.up ℤ) n

theorem zeroOn (i : I) (h : p ∉ region a i) (n : ℤ) :
    IsZero ((H p n).obj (parts a X i)) := by
  exact (exactAt_iff_isZero_homology _ _).mp
    (ExactAt.of_isZero (insideCut (region a i) X p h n))

theorem atOne (i : I) (h : p ∈ region a i) (n : ℤ) :
    IsIso ((H p n).map (addIn a X i)) := by
  rw [H,Functor.comp_map,addIn]
  exact @Functor.map_isIso _ _ _ _ _ _ _ _ (unchanged (region a i) X h)

theorem quasi (w : supported a X) : QuasiIso (assemble a X) := by
  apply quasiTest
  intro p
  apply (quasiIso_iff _).mpr
  intro n
  rw [quasiIsoAt_iff_isIso_homologyMap]
  change IsIso ((H p n).map (biproduct.desc (addIn a X)))
  by_cases t : ∃ i, p ∈ a.S i
  · obtain ⟨i,h⟩ := t
    exact KSOnePart.glues (H p n) (parts a X) (addIn a X) i
      (fun j e => zeroOn a X j (elsewhere a i j h e) n)
      (atOne a X i (contains a i h) n)
  have u := not_exists.mp t
  exact KSOnePart.empty (H p n) (parts a X) (addIn a X)
    ((exactAt_iff_isZero_homology _ _).mp (w p u n))
    (fun i => atOne a X i (allOutside a u i) n)

end
end KSPartition