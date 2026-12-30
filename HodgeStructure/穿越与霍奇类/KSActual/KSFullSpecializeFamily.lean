import KSFullReducedDual

namespace KSSpecialize
open Filter Topology KSUniform KSKoszul
open scoped Matrix Manifold ContDiff
noncomputable section

open KSDeck (V Γ)
open KSSeed (Period displacement)
open KSRegular (FiniteAt)
variable {I J : Type}

/-- Functions defined near the common origin. No choice of values
away from that origin is used to impose equations. -/
def admissible (J : Type) : Subring (V → J → ℂ) where
  carrier := {x | uniform x}
  one_mem' := constant 1
  zero_mem' := constant 0
  add_mem' := fun h q => h.add q
  mul_mem' := fun h q => h.mul q
  neg_mem' := fun h => h.neg

abbrev Family (J : Type) := ↥(admissible J)

def germs (J : Type) : Family J →+* R J where
  toFun u := mk u.property
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

def read (z : V) (j : J) : Family J →+* ℂ where
  toFun u := u.val z j
  map_zero' := rfl
  map_one' := rfl
  map_add' _ _ := rfl
  map_mul' _ _ := rfl

theorem lift (x : R J) : ∃ f : Family J, germs J f=x := by
  obtain ⟨f,h,rfl⟩ := presents x
  exact ⟨⟨f,h⟩,rfl⟩

theorem same (x y : Family J) :
    germs J x=germs J y ↔ ∀ᶠ z in 𝓝 0, ∀ j, read z j x=read z j y := by
  change mk x.property=mk y.property ↔ _
  erw [equal]
  exact eventually_congr (Eventually.of_forall fun _ => funext_iff)

theorem oneEq (u v : Box (Family J)) :
    (fun i => germs J (u i)) = (fun i => germs J (v i)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j, (fun i => read z j (u i)) = (fun i => read z j (v i)) := by
  simp only [funext_iff,same]
  constructor
  · intro h
    filter_upwards [eventually_all.mpr h] with z e j i
    exact e i j
  intro h i
  filter_upwards [h] with z e j
  exact e j i

theorem twoEq (u v : Both (Family J)) :
    (fun i l => germs J (u i l)) = (fun i l => germs J (v i l)) ↔
    ∀ᶠ z in 𝓝 0, ∀ j, (fun i l => read z j (u i l)) = (fun i l => read z j (v i l)) := by
  simp only [funext_iff,same]
  constructor
  · intro h
    filter_upwards [eventually_all.mpr (fun i => eventually_all.mpr (h i))] with z e j i l
    exact e i l j
  intro h i l
  filter_upwards [h] with z e j
  exact e j i l

end
end KSSpecialize