import KSFullPunctureSeparates

namespace KSContact
open CategoryTheory CategoryTheory.Limits KSAperture KSPartition KSPieceMaps
open scoped Matrix Manifold ContDiff
noncomputable section

open KSOctet (space Sheaves)
open KSRectangular (Total Ambient)
open KSFlex (Local)
open DerivedCategory
open scoped KSOctet KSProbe KSSlit KSRealStalk
variable {I J : Type} [Fintype I] [Fintype J] {X Y : Total} {a : Sections I} {b : Sections J}
    (h : supported a X) (k : supported b Y)
    {z : space} {R : Type} [CommRing R] (φ : R →+* Local z)
    {n : ℤ} (f : ShiftedHom (Q.obj X) (Q.obj Y) n)

include h in
theorem absent (i : I) (u : z ∉ a.S i) (m : ℤ) :
    ((mapped z).obj (parts a X i)).ExactAt m := by
  by_cases t : z ∈ region a i
  · have r : ∀ j, z ∉ a.S j := by
      intro j v
      have e : i=j := Classical.byContradiction fun d => elsewhere a j i v d t
      exact u (e.symm ▸ v)
    let : IsIso ((mapped z).map (addIn a X i)) := unchanged (region a i) X t
    exact (h z r m).of_iso (asIso ((mapped z).map (addIn a X i))).symm
  exact HomologicalComplex.ExactAt.of_isZero (insideCut (region a i) X z t m)

def arrow (i : I) (j : J) :
    ShiftedHom (item a X i) (item b Y j) n :=
  KSFragment.cell (resolution a X h) (resolution b Y k) f i j

include h k in
theorem orthogonal (i : I) (j : J) (w : ¬(a.S i ∩ b.S j).Nonempty)
    (g : ShiftedHom (item a X i) (item b Y j) n) : g=0 := by
  let U : Domain := ⟨(b.S j)ᶜ,(b.closed j).isOpen_compl⟩
  apply KSPuncture.orthogonal U (parts a X i) (parts b Y j) _ _ g
  · intro y v
    have e : y ∈ b.S j := Classical.byContradiction v
    exact absent h i (fun d => w ⟨y,d,e⟩)
  exact fun _ u => absent k j u

end
end KSContact