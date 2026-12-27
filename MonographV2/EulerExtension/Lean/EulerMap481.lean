import ActualLES481

/-! Morphisms of integral sign-coefficient complexes for a commuting square of
pairs.  All maps below are covariant in the opposite module category. -/
namespace MultiplicationBudget.DropUnion.Twisted481.Euler
open CategoryTheory CategoryTheory.Limits HomologicalComplex
noncomputable section
set_option maxHeartbeats 950000
set_option maxRecDepth 3000

variable {A B C D E F : TopPair.{0}}

abbrev chains {X Y : TopPair.{0}} (p : X ⟶ Y) := TopPair.singularChainComplexMap p coeff

abbrev signComplex {X Y : TopPair.{0}} (p : X ⟶ Y) := kernel (chains p)
abbrev upstairs {X Y : TopPair.{0}} (p : X ⟶ Y) := kernel.ι (chains p)

def induced (p : A ⟶ B) (q : C ⟶ D)
    (f : A ⟶ C) (g : B ⟶ D) (square : f ≫ q = p ≫ g) :
    signComplex p ⟶ signComplex q :=
  kernel.lift (chains q) (upstairs p ≫ chains f) (by
    have e : chains f ≫ chains q = chains p ≫ chains g := by
      unfold chains
      rw [←TopPair.singularChainComplexMap_comp, square,
        TopPair.singularChainComplexMap_comp]
    rw [Category.assoc,e,←Category.assoc,kernel.condition,zero_comp])

theorem induced_ι (p : A ⟶ B) (q : C ⟶ D)
    (f : A ⟶ C) (g : B ⟶ D) (square : f ≫ q = p ≫ g) :
    induced p q f g square ≫ upstairs q = upstairs p ≫ chains f :=
  kernel.lift_ι _ _ _

theorem induced_comp (p : A ⟶ B) (q : C ⟶ D) (r : E ⟶ F)
    (f : A ⟶ C) (g : B ⟶ D) (sq : f ≫ q = p ≫ g)
    (h : C ⟶ E) (k : D ⟶ F) (sq' : h ≫ r = q ≫ k)
    (a : A ⟶ E) (b : B ⟶ F) (sq'' : a ≫ r = p ≫ b)
    (e : f ≫ h = a) :
    induced p q f g sq ≫ induced q r h k sq' = induced p r a b sq'' := by
  apply (cancel_mono (upstairs r)).mp
  rw [Category.assoc, induced_ι, ←Category.assoc, induced_ι, induced_ι, Category.assoc]
  unfold chains
  rw [←TopPair.singularChainComplexMap_comp,e]

theorem induced_zero (p : A ⟶ B) (q : C ⟶ D)
    (f : A ⟶ C) (g : B ⟶ D) (square : f ≫ q = p ≫ g)
    (hz : chains f = 0) : induced p q f g square = 0 := by
  apply (cancel_mono (upstairs q)).mp
  rw [induced_ι, hz, comp_zero,zero_comp]

theorem induced_top_eq (p : A ⟶ B) (q : C ⟶ D) (h : Epi (chains q))
    (hd : IsZero (D.singularHomology coeff 26))
    (f f' : A ⟶ C) (g g' : B ⟶ D)
    (sq : f ≫ q = p ≫ g) (sq' : f' ≫ q = p ≫ g')
    (he : TopPair.singularHomologyMap f coeff 25 =
          TopPair.singularHomologyMap f' coeff 25) :
    homologyMap (induced p q f g sq) 25 = homologyMap (induced p q f' g' sq') 25 := by
  have hm : Mono (homologyMap (upstairs q) 25) :=
    ((relative_short_exact (chains q)).homology_exact₁ 26 25 (by simp)).mono_g
      (hd.eq_of_src _ _)
  apply (cancel_mono (homologyMap (upstairs q) 25)).mp
  rw [←homologyMap_comp,←homologyMap_comp,induced_ι,induced_ι,
      homologyMap_comp,homologyMap_comp]
  exact congrArg (homologyMap (upstairs p) 25 ≫ ·) he

#print axioms induced_comp
#print axioms induced_zero
#print axioms induced_top_eq
end
end MultiplicationBudget.DropUnion.Twisted481.Euler
