import Mathlib.AlgebraicGeometry.AlgebraicCycle.Basic
import Mathlib.AlgebraicGeometry.Morphisms.ClosedImmersion
import Mathlib.AlgebraicGeometry.OrderOfVanishing.Basic
import Mathlib.Topology.KrullDimension

/-! Pure codimension cycles and rational equivalence on schemes. -/

open AlgebraicGeometry CategoryTheory Order
noncomputable section
namespace IsoSupport
universe u

abbrev Axis (X : Scheme.{u}) (i : ℕ) := {x : X // coheight x = i}
abbrev Cycle (X : Scheme.{u}) (i : ℕ) := Axis X i →₀ ℤ

variable {X : Scheme.{u}} {i : ℕ}

open scoped Classical in
def coeff (z : Cycle X i) (x : X) : ℤ :=
  if h : coheight x = i then z ⟨x, h⟩ else 0

@[simp] theorem coeff_axis (z : Cycle X i) (x : Axis X i) : coeff z x.1 = z x := by
  simp [coeff, x.2]

theorem coeff_pure (z : Cycle X i) {x : X} (hx : coeff z x ≠ 0) : coheight x = i := by
  by_contra h
  exact hx (by simp [coeff, h])

theorem coeff_finite (z : Cycle X i) : (Function.support (coeff z)).Finite := by
  refine (z.support.finite_toSet.image Subtype.val).subset ?_
  intro x hx
  let a : Axis X i := ⟨x, coeff_pure z hx⟩
  exact ⟨a, Finsupp.mem_support_iff.mpr (by rwa [← coeff_axis]), rfl⟩

def asCycle (X : Scheme.{u}) (i : ℕ) : Cycle X i →+ AlgebraicCycle X ℤ where
  toFun z := ⟨coeff z, Set.subset_univ _, fun _ _ =>
    ⟨Set.univ, Filter.univ_mem, by simpa using coeff_finite z⟩⟩
  map_zero' := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    change coeff (0 : Cycle X i) x = 0
    simp [coeff]
  map_add' z w := by
    apply Function.locallyFinsuppWithin.ext
    intro x
    change coeff (z + w) x = coeff z x + coeff w x
    by_cases h : coheight x = i <;> simp [coeff, h]

theorem asCycle_pure (z : Cycle X i) :
    (asCycle X i z).support ⊆ {x : X | coheight x = i} :=
  fun _ h => coeff_pure z h

theorem asCycle_injective (X : Scheme.{u}) (i : ℕ) : Function.Injective (asCycle X i) := by
  intro z w h
  ext x
  rw [← coeff_axis, ← coeff_axis w]
  exact DFunLike.congr_fun h x.1

def ofPure (c : AlgebraicCycle X ℤ) (hf : c.support.Finite) (i : ℕ) : Cycle X i :=
  Finsupp.ofSupportFinite (fun x : Axis X i => c x.1)
    (hf.preimage (Set.injOn_of_injective Subtype.val_injective))

theorem asCycle_ofPure (c : AlgebraicCycle X ℤ) (hf : c.support.Finite)
    (hc : c.support ⊆ {x : X | coheight x = i}) : asCycle X i (ofPure c hf i) = c := by
  apply Function.locallyFinsuppWithin.ext
  intro x
  change coeff (ofPure c hf i) x = c x
  by_cases h : coheight x = i
  · rw [coeff, dite_eq_left h]
    rfl
  · rw [coeff, dite_eq_right h]
    exact (by_contra fun he => h (hc (Ne.symm he)))

theorem asCycle_range [CompactSpace X] (c : AlgebraicCycle X ℤ) :
    c ∈ (asCycle X i).range ↔ c.support ⊆ {x : X | coheight x = i} := by
  constructor
  · rintro ⟨z, rfl⟩
    exact asCycle_pure z
  · intro h
    exact ⟨_, asCycle_ofPure c c.finite_support h⟩

theorem finite_ord [IsIntegral X] [IsNoetherian X] (f : X.functionField) :
    (Function.support (Scheme.ord f)).Finite := by
  by_cases hf : f = 0
  · simp [hf]
  obtain ⟨U, _, g, hU, rfl, hg⟩ := exists_isUnit_germ_eq X f hf
  let Z := (U : Set X)ᶜ
  have hZ : IsClosed Z := U.isOpen.isClosed_compl
  have : QuasiSober Z := hZ.isClosedEmbedding_subtypeVal.quasiSober
  have hn : closure Z ≠ Set.univ := by
    rw [hZ.closure_eq]
    obtain ⟨⟨x, hx⟩⟩ := hU
    exact fun h => (show x ∈ Z from h.symm ▸ Set.mem_univ x) hx
  refine (TopologicalSpace.NoetherianSpace.finite_coheight_one_of_closure_ne_univ hn).subset ?_
  intro x hx
  exact ⟨fun h => hx (Scheme.ord_of_isUnit hg h),
    by_contra fun h => hx (Scheme.ord_eq_zero_of_coheight_neq_one h _)⟩


/-- Integral closed subschemes contributing principal divisors in codimension i.
    The shift is stated explicitly so this definition also makes sense on noncatenary schemes. -/
structure Chart (X : Scheme.{u}) (i : ℕ) where
  Y : Scheme.{u}
  ι : Y ⟶ X
  [integral : IsIntegral Y]
  [noetherian : IsNoetherian Y]
  [closed : IsClosedImmersion ι]
  generic : coheight (ι (genericPoint Y)) + 1 = i
  shift : ∀ y : Y, coheight y = 1 → coheight (ι y) = i

attribute [instance] Chart.integral Chart.noetherian Chart.closed

def Chart.axes (c : Chart X i) : Axis c.Y 1 ↪ Axis X i where
  toFun y := ⟨c.ι y.1, c.shift y.1 (by simpa using y.2)⟩
  inj' := fun _ _ h => Subtype.ext (c.ι.isClosedEmbedding.injective (congrArg Subtype.val h))

def ordCycle {Y : Scheme.{u}} [IsIntegral Y] [IsNoetherian Y]
    (f : Y.functionField) : Cycle Y 1 :=
  Finsupp.ofSupportFinite (fun x : Axis Y 1 => Scheme.ord f x.1)
    ((finite_ord f).preimage (Set.injOn_of_injective Subtype.val_injective))

def Chart.div (c : Chart X i) (f : c.Y.functionField) : Cycle X i :=
  Finsupp.embDomain c.axes (ordCycle f)

theorem Chart.div_apply (c : Chart X i) (f : c.Y.functionField) (y : Axis c.Y 1) :
    c.div f (c.axes y) = Scheme.ord f y.1 :=
  Finsupp.embDomain_apply_self c.axes (ordCycle f) y

theorem Chart.div_outside (c : Chart X i) (f : c.Y.functionField) (x : Axis X i)
    (h : x ∉ Set.range c.axes) : c.div f x = 0 :=
  Finsupp.embDomain_of_notMem_range _ _ _ h

def principal (X : Scheme.{u}) (i : ℕ) : Set (Cycle X i) :=
  {z | ∃ c : Chart X i, ∃ f : c.Y.functionField, f ≠ 0 ∧ c.div f = z}

def relations (X : Scheme.{u}) (i : ℕ) : AddSubgroup (Cycle X i) :=
  AddSubgroup.closure (principal X i)

abbrev Chow (X : Scheme.{u}) (i : ℕ) := Cycle X i ⧸ relations X i

def classOf (X : Scheme.{u}) (i : ℕ) : Cycle X i →+ Chow X i :=
  QuotientAddGroup.mk' (relations X i)

theorem classOf_surjective (X : Scheme.{u}) (i : ℕ) :
    Function.Surjective (classOf X i) := QuotientAddGroup.mk'_surjective _

theorem classOf_eq_zero (z : Cycle X i) : classOf X i z = 0 ↔ z ∈ relations X i :=
  QuotientAddGroup.eq_zero_iff z

theorem classOf_div (c : Chart X i) (f : c.Y.functionField) (hf : f ≠ 0) :
    classOf X i (c.div f) = 0 :=
  (classOf_eq_zero _).mpr (AddSubgroup.subset_closure ⟨c, f, hf, rfl⟩)

theorem relations_zero (X : Scheme.{u}) : relations X 0 = ⊥ := by
  refine bot_unique ((AddSubgroup.closure_le _).mpr ?_)
  rintro _ ⟨c, _, _, _⟩
  have h := c.generic
  simp at h

end IsoSupport
