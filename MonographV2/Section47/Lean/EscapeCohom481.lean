import FreeEdge481
import SupportMove481
import Mathlib.Topology.Homotopy.Lifting

/-! A deformation missing a point kills the corresponding local cohomology classes.
The same holds on any cover by the homotopy lifting property. -/
namespace MultiplicationBudget.DropUnion.Twisted481
open Set CategoryTheory CategoryTheory.Limits
noncomputable section

theorem lift_escapes {E X : Type} [TopologicalSpace E] [TopologicalSpace X]
    {p : E → X} (hp : IsCoveringMap p) {D : Set X} {e : E} (h : Escapes D (p e)) :
    Escapes (p ⁻¹' D) e := by
  obtain ⟨F, h0, hD, hmiss⟩ := h
  let K : C(unitInterval × E, X) :=
    ⟨fun z => F (z.1,p z.2), F.continuous.comp (continuous_fst.prodMk
      (hp.continuous.comp continuous_snd))⟩
  have hK (z : E) : K (0,z) = p (ContinuousMap.id E z) := h0 _
  let L := hp.liftHomotopy K (ContinuousMap.id E) hK
  have hL (t : unitInterval) (z : E) : p (L (t,z)) = F (t,p z) :=
    congrFun (hp.liftHomotopy_lifts K (ContinuousMap.id E) hK) (t,z)
  refine ⟨L, hp.liftHomotopy_zero K _ hK, ?_, ?_⟩
  · intro t z hz
    have hc : Continuous fun s : unitInterval => L (s,z) :=
      L.continuous.comp (continuous_id.prodMk continuous_const)
    have he (a b : unitInterval) : p (L (a,z)) = p (L (b,z)) := by
      rw [hL, hL, hD a _ hz, hD b _ hz]
    exact (hp.const_of_comp hc he t 0).trans (hp.liftHomotopy_zero K _ hK z)
  · intro z he
    exact hmiss _ ((hL 1 z).symm.trans (congrArg p he))

theorem Escapes.off {X : Type} [TopologicalSpace X] {D : Set X} {x : X}
    (h : Escapes D x) : x ∉ D := by
  obtain ⟨H, _, hD, hn⟩ := h
  exact fun hx => hn x (hD 1 x hx)

theorem Escapes.extend_zero {X : Type} [TopologicalSpace X] {D : Set X} {x : X}
    (h : Escapes D x) (n : ℕ) : extendAt D n x h.off = 0 := by
  have ho := h.off
  obtain ⟨H, h0, hD, hn⟩ := h
  let f : TopCat.of X ⟶ TopCat.of X :=
    TopCat.ofHom ⟨fun y => H (1,y), H.continuous.comp (continuous_const.prodMk continuous_id)⟩
  let g : TopCat.of X ⟶ TopCat.of (↥({x}ᶜ : Set X)) :=
    TopCat.ofHom ⟨fun y => ⟨f y, hn y⟩, f.hom.continuous.subtype_mk _⟩
  let F : (ContinuousMap.id X).Homotopy f.hom := {
    toFun := H
    continuous_toFun := H.continuous
    map_zero_left := h0
    map_one_left := fun _ => rfl }
  have hk (t : unitInterval) (y : X) (hy : y ∈ D) : F (t,y) ∈ ({x}ᶜ : Set X) :=
    fun he => ho ((show y = x from (hD t y hy).symm.trans he) ▸ hy)
  have hm := TopPair.ofSubsetHomotopy (X := TopCat.of X) (Y := TopCat.of X) (g₀ := 𝟙 (TopCat.of X)) (g₁ := f)
    (B := D) (B' := {x}ᶜ) F hk
  have hmo := hm.congr_singularHomologyMap intOp n
  have hz := hmo.trans (TopPair.singularHomologyMap_eq_zero_of_fac _ intOp g rfl n)
  unfold extendAt
  rw [hz, unop_zero]

theorem Escapes.image_zero {X : Type} [TopologicalSpace X] {D : Set X} {x : X}
    {M : ModuleCat.{0} ℤ} {n : ℕ} (q : relInt D n ⟶ M) (h : Escapes D x) :
    localImage q x = ⊥ := by
  rw [localImage, dite_eq_left h.off, h.extend_zero n, zero_comp]
  exact LinearMap.range_zero

#print axioms lift_escapes
#print axioms Escapes.off
#print axioms Escapes.extend_zero
#print axioms Escapes.image_zero
end
end MultiplicationBudget.DropUnion.Twisted481
