import EulerMap481
import TauCeti.AlgebraicTopology.Singular.Homotopy.Invariance

/-! The two end inclusions agree on twisted H^25.  For this particular pair
one can prove the fact from ordinary homotopy invariance in degrees 25 and 26,
without choosing a lift of any twisted class on a Thom space. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option maxHeartbeats 1100000
set_option maxRecDepth 3000

variable {X : Type} [TopologicalSpace X] (D : Set X)

abbrev pairOf (D : Set X) := TopPair.ofSubset (X := TopCat.of X) D
def cylSet (D : Set X) : Set (unitInterval × X) := Prod.snd ⁻¹' D
abbrev cylinder (D : Set X) := pairOf (cylSet D)

def atTime (t : unitInterval) : TopCat.of X ⟶ TopCat.of (unitInterval × X) :=
  TopCat.ofHom ⟨fun x => (t,x),continuous_const.prodMk continuous_id⟩

def enter (t : unitInterval) : pairOf D ⟶ cylinder D :=
  TopPair.ofSubsetMap (atTime t) (fun _ h => h)

def project : cylinder D ⟶ pairOf D :=
  TopPair.ofSubsetMap (TopCat.ofHom ⟨Prod.snd,continuous_snd⟩) (fun _ h => h)

theorem ordinary_ends (k : ℕ) :
    TopPair.singularHomologyMap (enter D 0) coeff k =
    TopPair.singularHomologyMap (enter D 1) coeff k := by
  let F : (atTime (X := X) 0).hom.Homotopy (atTime 1).hom :=
    ⟨ContinuousMap.id _,fun _ => rfl,fun _ => rfl⟩
  have hF : TopPair.Homotopy (enter D 0) (enter D 1) :=
    TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of (unitInterval × X))
      (g₀ := atTime 0) (g₁ := atTime 1)
      (B := D) (B' := cylSet D) F (fun _ _ h => h)
  exact hF.congr_singularHomologyMap coeff k

theorem ordinary_cylinder (k : ℕ) (h : IsZero ((pairOf D).singularHomology coeff k)) :
    IsZero ((cylinder D).singularHomology coeff k) := by
  let p : TopCat.of (unitInterval × X) ⟶ TopCat.of (unitInterval × X) :=
    TopCat.ofHom ⟨fun x => ((0:unitInterval),x.2),continuous_const.prodMk continuous_snd⟩
  let F : p.hom.Homotopy (ContinuousMap.id _) := {
    toFun := fun y => (y.1*y.2.1,y.2.2)
    continuous_toFun := by fun_prop
    map_zero_left := by intro x; exact Prod.ext (zero_mul _) rfl
    map_one_left := by intro x; exact Prod.ext (one_mul _) rfl }
  have eq : TopPair.singularHomologyMap (project D ≫ enter D 0) coeff k =
      TopPair.singularHomologyMap (𝟙 (cylinder D)) coeff k := by
    have hm : TopPair.Homotopy (project D ≫ enter D 0) (𝟙 (cylinder D)) :=
      TopPair.ofSubsetHomotopy (X := TopCat.of (unitInterval × X)) (Y := TopCat.of (unitInterval × X))
        (g₀ := p) (g₁ := 𝟙 (TopCat.of (unitInterval × X)))
        (B := cylSet D) (B' := cylSet D) F (fun _ _ ht => ht)
    exact hm.congr_singularHomologyMap coeff k
  rw [TopPair.singularHomologyMap_comp,TopPair.singularHomologyMap_id,
    h.eq_of_tgt (TopPair.singularHomologyMap (project D) coeff k) 0,zero_comp] at eq
  rw [IsZero.iff_id_eq_zero]
  exact eq.symm

def cylProj : TopCat.of (unitInterval × SheetSpace) ⟶ TopCat.of (unitInterval × Plane) :=
  TopCat.ofHom ⟨fun x => (x.1,basePlane x.2),
    continuous_fst.prodMk (basePlane_continuous.comp continuous_snd)⟩

def cylCover : cylinder upperDrop ⟶ cylinder lowerDrop :=
  TopPair.ofSubsetMap cylProj (fun _ h => h)

theorem epi_cylCover : Epi (chains cylCover) := by
  have hu : Function.Surjective cylProj := by
    rintro ⟨t,x⟩
    obtain ⟨w,rfl⟩ := basePlane_surjective x
    exact ⟨(t,w),rfl⟩
  apply epi_relative_lifts coeff cylProj _ hu
  have : CompactSpace SheetSpace := compact_sheetSpace
  apply covering_of_free_swap cylProj cylProj.hom.continuous hu
    (fun x => (x.1,otherSheet x.2)) (continuous_fst.prodMk
      (otherSheet_continuous.comp continuous_snd)) (fun x he => otherSheet_ne _ (congrArg Prod.snd he))
    (fun _ => rfl)
  rintro ⟨s,a⟩ ⟨t,b⟩ h
  have ht : s = t := congrArg Prod.fst h
  subst t
  have he : basePlane a = basePlane b := congrArg Prod.snd h
  rcases sheet_fiber he with h|h
  · exact Or.inl (Prod.ext rfl h)
  · exact Or.inr (Prod.ext rfl h)

def endMap (t : unitInterval) : signComplex coverMap ⟶ signComplex cylCover :=
  induced coverMap cylCover (enter upperDrop t) (enter lowerDrop t) rfl

theorem twisted_ends (van : baseVanishing) :
    homologyMap (endMap 0) 25 = homologyMap (endMap 1) 25 :=
  induced_top_eq coverMap cylCover epi_cylCover (ordinary_cylinder lowerDrop 26 van)
    _ _ _ _ rfl rfl (ordinary_ends upperDrop 25)

#print axioms ordinary_ends
#print axioms ordinary_cylinder
#print axioms epi_cylCover
#print axioms twisted_ends
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
