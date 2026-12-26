module

public import RankCompetition.TR05.FanCorners

/-!
Every angular coordinate at a site has a unique complementary value
in its own factor. The indexing also works when the site is not the
reference point of the affine chart.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Finset Filter StructureCompetition.RealProjection
open scoped Topology Classical
namespace RankCompetition.TR05.Fan

open RankCompetition.TR05.Group RankCompetition.TR05.Group.Block
open RankCompetition.TR05.Confluence
variable {I J K Q L R M A B : Type}

namespace Vertices
variable {d : ℕ} {n : Fin d → ℕ} {S : Finset (Fin d)} (p : Full n)

def other (a : Cell n S) (i : Coord p S) : Fin (n i.1) :=
  Equiv.swap (p i.1) (a i.1) i.2.val

def star (a : Cell n S) (i : Coord p S) : Cell n S :=
  Function.update a i.1 (other p a i)

theorem star_same (a : Cell n S) (i : Coord p S) : star p a i i.1 = other p a i := by
  simp [star]

theorem star_off (a : Cell n S) (i : Coord p S) {j : S} (hj : j ≠ i.1) :
    star p a i j = a j := Function.update_of_ne hj _ _

theorem star_ne (a : Cell n S) (i : Coord p S) : star p a i i.1 ≠ a i.1 := by
  rw [star_same,other]
  simpa using (Equiv.swap (p i.1) (a i.1)).injective.ne i.2.property

theorem star_diff (a : Cell n S) (i : Coord p S) : star p a i ≠ a :=
  fun h => star_ne p a i (congrFun h i.1)

theorem star_inj (a : Cell n S) : Function.Injective (star p a) := by
  rintro ⟨i,x⟩ ⟨j,y⟩ he
  by_cases h : i = j
  · subst j
    have hm : other p a ⟨i,x⟩ = other p a ⟨i,y⟩ := by
      simpa only [star,Function.update_self] using congrFun he i
    have hh : x = y := Subtype.ext ((Equiv.swap (p i) (a i)).injective hm)
    rw [hh]
  exact False.elim (star_ne p a ⟨i,x⟩ ((congrFun he i).trans (star_off p a ⟨j,y⟩ h)))

theorem star_pivot (i : Coord p S) : star p (origin p S) i = single p S i := by
  simp [star,other,origin,single]

theorem vertex_pivot (S : Finset (Fin d)) :
    lift (chart p S) (origin p S) = 0 := by
  change lift (chart p S) (chart p S).pivot = _
  ext i
  simp [lift,Chart.empty]

theorem vertex_single (i : Coord p S) :
    lift (chart p S) (single p S i) = Pi.single i 1 := by
  change lift (chart p S) ((chart p S).site i) = _
  ext j
  simp [lift,Chart.single,Pi.single_apply]

theorem alternatives (a : Cell n S) (i : S) (x : Fin (n i)) :
    Function.update a i x = a ∨ ∃ j : Coord p S, Function.update a i x = star p a j := by
  by_cases h : x = a i
  · simp [h]
  let t := Equiv.swap (p i) (a i)
  have hh : t.symm x ≠ p i := by
    intro he
    have hv := t.symm_apply_eq.mp he
    exact h (by simpa [t] using hv)
  refine .inr ⟨⟨i,t.symm x,hh⟩,?_⟩
  change Function.update a i x = Function.update a i (t (t.symm x))
  rw [t.apply_symm_apply]

end Vertices

end RankCompetition.TR05.Fan
