module

public import Mathlib.Topology.Algebra.Module.FiniteDimension
public import Mathlib.Topology.Baire.CompleteMetrizable
public import Mathlib.Analysis.Normed.Module.Basic
public import Mathlib.Tactic

/-!
# Orthant slices and generic translations

A slice is described by an offset b and a linear space W of directions.
All active-coordinate statements use the original labels, including any
labels that are redundant before perturbation.
-/

@[expose] public section
set_option autoImplicit false
noncomputable section
open Module Set Filter Topology
namespace RankCompetition.NR01.Odd.Slice

variable {I : Type*} [Fintype I]

def active (x : I → ℝ) : Finset I := Finset.univ.filter fun i => x i = 0

@[simp] theorem mem_active {x : I → ℝ} {i : I} : i ∈ active x ↔ x i = 0 := by
  simp [active]

def Feasible (W : Submodule ℝ (I → ℝ)) (b x : I → ℝ) : Prop :=
  x - b ∈ W ∧ ∀ i, 0 ≤ x i

def Determines (W : Submodule ℝ (I → ℝ)) (S : Finset I) : Prop :=
  ∀ z ∈ W, (∀ i ∈ S, z i = 0) → z = 0

def Vertex (W : Submodule ℝ (I → ℝ)) (b x : I → ℝ) : Prop :=
  Feasible W b x ∧ Determines W (active x)

def evalOn (I : Type*) (S : Finset I) : (I → ℝ) →ₗ[ℝ] (S → ℝ) :=
  LinearMap.pi fun i => LinearMap.proj (i : I)

def restr (W : Submodule ℝ (I → ℝ)) (S : Finset I) : W →ₗ[ℝ] (S → ℝ) :=
  (evalOn I S).comp W.subtype

def Generic (W : Submodule ℝ (I → ℝ)) (b : I → ℝ) : Prop :=
  ∀ S : Finset I, evalOn I S b ∈ (restr W S).range → Function.Surjective (restr W S)

def BasisSet (W : Submodule ℝ (I → ℝ)) (S : Finset I) : Prop :=
  Function.Bijective (restr W S)

variable {W : Submodule ℝ (I → ℝ)} {S : Finset I} {b c x y : I → ℝ}

omit [Fintype I] in
theorem diff_mem (hx : x - b ∈ W) (hy : y - b ∈ W) : x - y ∈ W := by
  simpa only [sub_sub_sub_cancel_right] using W.sub_mem hx hy

omit [Fintype I] in
theorem Determines.unique (h : Determines W S)
    (hx : x - b ∈ W) (hy : y - b ∈ W) (he : ∀ i ∈ S, x i = y i) : x = y := by
  apply sub_eq_zero.mp
  exact h _ (diff_mem hx hy) fun i hi => sub_eq_zero.mpr (he i hi)

omit [Fintype I] in
theorem Determines.inj (h : Determines W S) : Function.Injective (restr W S) := by
  intro u v e
  apply Subtype.ext
  apply sub_eq_zero.mp
  apply h _ (W.sub_mem u.property v.property)
  intro i hi
  exact sub_eq_zero.mpr (congrFun e ⟨i, hi⟩)

omit [Fintype I] in
theorem determines_of_inj (h : Function.Injective (restr W S)) : Determines W S := by
  intro z hz he
  have e : (⟨z, hz⟩ : W) = 0 := h (funext fun i => he i i.property)
  exact congrArg Subtype.val e

theorem Generic.surj (h : Generic W b) (hx : x - b ∈ W) (hs : S ⊆ active x) :
    Function.Surjective (restr W S) := by
  apply h
  refine ⟨⟨-(x-b), W.neg_mem hx⟩, ?_⟩
  ext i
  change -(x i - b i) = b i
  rw [mem_active.mp (hs i.property)]
  ring

theorem Generic.basis (h : Generic W b) (hx : Vertex W b x) :
    BasisSet W (active x) :=
  ⟨hx.2.inj, h.surj hx.1.1 (Finset.Subset.refl _)⟩

omit [Fintype I] in
theorem BasisSet.card (h : BasisSet W S) : S.card = finrank ℝ W := by
  have hfin := (LinearEquiv.ofBijective (restr W S) h).finrank_eq
  simpa only [finrank_pi, Fintype.card_coe] using hfin.symm

theorem Generic.card_le (h : Generic W b) (hx : x - b ∈ W) :
    (active x).card ≤ finrank ℝ W := by
  simpa only [finrank_pi, Fintype.card_coe] using
    LinearMap.finrank_le_finrank_of_surjective (h.surj hx (Finset.Subset.refl _))

theorem Vertex.unique (hx : Vertex W b x) (hy : y - b ∈ W)
    (hs : active x ⊆ active y) : x = y :=
  hx.2.unique hx.1.1 hy fun _ hi => (mem_active.mp hi).trans (mem_active.mp (hs hi)).symm

omit [Fintype I] in
theorem dense_outside {P : Submodule ℝ (I → ℝ)} (hp : P ≠ ⊤) :
    Dense (↑P : Set (I → ℝ))ᶜ := by
  rw [dense_iff_inter_open]
  intro U ho hu
  by_contra he
  apply hp
  apply P.eq_top_of_nonempty_interior'
  apply hu.mono
  rw [ho.subset_interior_iff]
  exact fun x hx => by
    by_contra h
    exact he ⟨x, hx, h⟩

omit [Fintype I] in
theorem evalOn_surjective (S : Finset I) : Function.Surjective (evalOn I S) := by
  classical
  intro z
  refine ⟨fun i => if h : i ∈ S then z ⟨i, h⟩ else 0, ?_⟩
  ext i
  change (if h : i.val ∈ S then z ⟨i.val, h⟩ else 0) = z i
  simp [i.property]

theorem generic_dense (W : Submodule ℝ (I → ℝ)) : Dense {b | Generic W b} := by
  let s (S : Finset I) := {b | evalOn I S b ∈ (restr W S).range →
    Function.Surjective (restr W S)}
  have main (S : Finset I) : IsOpen (s S) ∧ Dense (s S) := by
    by_cases h : Function.Surjective (restr W S)
    · have e : s S = univ := Set.eq_univ_of_forall fun _ _ => h
      rw [e]
      exact ⟨isOpen_univ, dense_univ⟩
    let P := (restr W S).range.comap (evalOn I S)
    have hp : P ≠ ⊤ := by
      intro e
      apply h
      intro z
      obtain ⟨v, rfl⟩ := evalOn_surjective S z
      exact (Submodule.eq_top_iff'.mp e v : v ∈ P)
    have e : s S = (↑P : Set (I → ℝ))ᶜ := by
      ext b
      change (_ → Function.Surjective (restr W S)) ↔ b ∉ P
      simp only [h, imp_false]
      rfl
    rw [e]
    exact ⟨P.isClosed_of_finiteDimensional.isOpen_compl, dense_outside hp⟩
  have e : {b | Generic W b} = ⋂ S, s S := by
    ext b
    simp only [Generic, s, Set.mem_ofPred_eq, Set.mem_iInter]
  rw [e]
  exact dense_iInter_of_isOpen (fun S => (main S).1) fun S => (main S).2

/-- Solve the chosen independent coordinate equations in any translate. -/
def solve (h : BasisSet W S) : (I → ℝ) →ₗ[ℝ] (I → ℝ) :=
  LinearMap.id - W.subtype.comp
    ((LinearEquiv.ofBijective (restr W S) h).symm.toLinearMap.comp (evalOn I S))

theorem solve_spec (h : BasisSet W S) (b : I → ℝ) :
    solve h b - b ∈ W ∧ S ⊆ active (solve h b) := by
  let e := LinearEquiv.ofBijective (restr W S) h
  let u := e.symm (evalOn I S b)
  have hu : restr W S u = evalOn I S b := e.apply_symm_apply _
  constructor
  · change b - u.val - b ∈ W
    simp
  · intro i hi
    rw [mem_active]
    change b i - u.val i = 0
    exact sub_eq_zero.mpr (congrFun hu ⟨i, hi⟩).symm

theorem solve_eq (h : BasisSet W S) (hx : x - b ∈ W) (hs : S ⊆ active x) :
    solve h b = x := by
  obtain ⟨hw, ht⟩ := solve_spec h b
  exact (determines_of_inj h.1).unique hw hx fun _ hi =>
    (mem_active.mp (ht hi)).trans (mem_active.mp (hs hi)).symm

def Preserves (W : Submodule ℝ (I → ℝ)) (b c : I → ℝ) : Prop :=
  ∀ S : Finset I, ∀ h : BasisSet W S, ∀ i : I,
    (0 < solve h b i → 0 < solve h c i) ∧ (solve h b i < 0 → solve h c i < 0)

theorem exists_generic (W : Submodule ℝ (I → ℝ)) (b : I → ℝ)
    (hb : ∀ i, 0 < b i) :
    ∃ c, Generic W c ∧ (∀ i, 0 < c i) ∧ Preserves W b c := by
  have hp : ∀ᶠ c in 𝓝 b, ∀ i, 0 < c i := by
    rw [eventually_all]
    exact fun i => continuousAt_const.eventually_lt
      (continuous_apply i).continuousAt (hb i)
  have ht : ∀ᶠ c in 𝓝 b, Preserves W b c := by
    unfold Preserves
    rw [eventually_all]
    intro S
    rw [eventually_all]
    intro h
    rw [eventually_all]
    intro i
    have hc : ContinuousAt (fun y => solve h y i) b :=
      ((continuous_apply i).comp (solve h).continuous_of_finiteDimensional).continuousAt
    have hpos : ∀ᶠ c in 𝓝 b, 0 < solve h b i → 0 < solve h c i := by
      rw [eventually_all]
      exact fun h' => continuousAt_const.eventually_lt hc h'
    have hneg : ∀ᶠ c in 𝓝 b, solve h b i < 0 → solve h c i < 0 := by
      rw [eventually_all]
      exact fun h' => hc.eventually_lt continuousAt_const h'
    exact hpos.and hneg
  exact (generic_dense W).inter_nhds_nonempty (hp.and ht)

end RankCompetition.NR01.Odd.Slice
