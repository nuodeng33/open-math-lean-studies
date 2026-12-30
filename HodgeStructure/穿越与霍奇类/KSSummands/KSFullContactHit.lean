import KSFullContactOn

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

theorem hits [HasDerivedCategory.{1} (ModuleCat.{0} R)] (i : I) (j : J)
    (u : z ∈ a.S i) (v : z ∈ b.S j)
    (e : (KSSlit.atLift φ).mapDerivedCategory.map f≠0) :
    arrow h k f i j≠0 := by
  let F := (KSSlit.atLift φ).mapDerivedCategory
  have t : IsIso (F.map (put a X i)) := enters φ i u
  have r : IsIso (F.map ((get b Y k j)⟦n⟧')) := by
    have t' : IsIso (F.map (get b Y k j)) := exits k φ j v
    apply (NatIso.isIso_map_iff (F.commShiftIso n) (get b Y k j)).mpr
    rw [Functor.comp_map]
    infer_instance
  intro w
  change put a X i ≫ f ≫ (get b Y k j)⟦n⟧'=0 at w
  have c := congrArg F.map w
  rw [Functor.map_comp,Functor.map_comp,Functor.map_zero] at c
  apply e
  change F.map f=0
  rw [←cancel_mono (F.map ((get b Y k j)⟦n⟧')),zero_comp,
    ←cancel_epi (F.map (put a X i)),comp_zero]
  exact c

theorem criterion (i : I) (j : J)
    (e : ∀ z ∈ a.S i ∩ b.S j, ∃ (R : Type) (_c : CommRing R)
      (s : R →+* Local z) (_u : HasDerivedCategory.{1} (ModuleCat.{0} R)),
      (KSSlit.atLift s).mapDerivedCategory.map f≠0) :
    arrow h k f i j≠0 ↔ (a.S i ∩ b.S j).Nonempty := by
  constructor
  · intro t
    exact Classical.byContradiction fun d => t (orthogonal h k i j d _)
  rintro ⟨z,r⟩
  obtain ⟨R',u,s,l,w⟩ := e z r
  exact hits h k s f i j r.1 r.2 w

end
end KSContact