import IsoFrameConjugacy
import IsoFrameExpansion

noncomputable section

namespace IsoFrame.Bridge

open scoped Classical

abbrev MarkedForm (I : Type*) := (I → LC) →ₘₗ[ℂ] ℂ

variable {I : Type*}

def toStandard (e : I → LC ≃ₗ[ℂ] W) (F : MarkedForm I) : IsoInvariant.Form ℂ I :=
  F.compLinearMap fun i => (e i).symm.toLinearMap

theorem toStandard_eval (e : I → LC ≃ₗ[ℂ] W) (F : MarkedForm I) (x : I → LC) :
    toStandard e F (fun i => e i (x i)) = F x := by
  simp only [toStandard, MultilinearMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
    LinearEquiv.symm_apply_apply]

theorem toStandard_fixed_iff (e : I → LC ≃ₗ[ℂ] W) (F : MarkedForm I) :
    IsoInvariant.SOFixed (toStandard e F) ↔
    ∀ g, SpecialOrthogonal g → ∀ x : I → LC,
      F (fun i => (e i).symm.conj (standardAction g) (x i)) = F x := by
  constructor
  · intro h g hg x
    have he := h g hg.1 hg.2 (fun i => e i (x i))
    rw [toStandard_eval] at he
    exact he
  · intro h g hd hg z
    have he := h g ⟨hd, hg⟩ (fun i => (e i).symm (z i))
    simpa only [toStandard, MultilinearMap.compLinearMap_apply, LinearEquiv.coe_toLinearMap,
      LinearEquiv.conj_apply_apply, LinearEquiv.symm_symm, LinearEquiv.apply_symm_apply,
      standardAction_apply] using he

def PureFixed (s d : ℂ) (F : MarkedForm I) : Prop :=
  ∀ A, Rotation s d A → ∀ x : I → LC, F (fun i => A (x i)) = F x

def StarFixed [DecidableEq I] (s d : ℂ) (t : I) (F : MarkedForm I) : Prop :=
  ∀ A B, Rotation s d A → Rotation 1 d B → Compatible s d A B →
    ∀ x : I → LC, F (fun i => if i = t then B (x i) else A (x i)) = F x

section Coordinates

variable (s d : ℂ) (hs : s ≠ 0) (hd : d ≠ 0)

theorem pure_fixed_iff (F : MarkedForm I) :
    IsoInvariant.SOFixed (toStandard (fun _ => coordsEquiv s d hs hd) F) ↔
      PureFixed s d F := by
  rw [toStandard_fixed_iff]
  constructor
  · intro h A hA x
    obtain ⟨g, hg, rfl⟩ := (rotation_iff s d hs hd).mp hA
    exact h g hg x
  · intro h g hg
    exact h _ (rotate_rotation s d hs hd g hg.1 hg.2)

variable [DecidableEq I] (t : I)

def starEquiv (i : I) : LC ≃ₗ[ℂ] W :=
  if i = t then coordsEquiv 1 d one_ne_zero hd else coordsEquiv s d hs hd

theorem starEquiv_action (i : I) (g : Orth) (x : LC) :
    (starEquiv s d hs hd t i).symm.conj (standardAction g) x =
      if i = t then rotate 1 d one_ne_zero hd g x else rotate s d hs hd g x := by
  unfold starEquiv
  split <;> rfl

theorem star_fixed_iff (F : MarkedForm I) :
    IsoInvariant.SOFixed (toStandard (starEquiv s d hs hd t) F) ↔ StarFixed s d t F := by
  rw [toStandard_fixed_iff]
  simp only [starEquiv_action]
  constructor
  · intro h A B hA hB hab x
    obtain ⟨g, hg, rfl, rfl⟩ := (simultaneous_iff s d hs hd).mp ⟨hA, hB, hab⟩
    exact h g hg x
  · intro h g hg
    exact h _ _ (rotate_rotation s d hs hd g hg.1 hg.2)
      (rotate_rotation 1 d one_ne_zero hd g hg.1 hg.2) (rotate_compatible s d hs hd g)

end Coordinates

section Integral

variable [Fintype I] [LinearOrder I] (s d : ℤ) (hs : s ≠ 0) (hd : d ≠ 0)
include hs hd

/-- A pure invariant on the marked complex vector space, evaluated on the integral lattice. -/
theorem marked_expansion_pure {F : MarkedForm I} (h : PureFixed s d F)
    (hc : Fintype.card I ≤ 20) :
    ∃ c : Iso.Matching I → ℂ, ∀ x : I → L,
      F (fun i => castH (x i)) = ∑ σ, c σ * ↑(Iso.diagram Marked.pair s d σ x) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hf := (pure_fixed_iff s d hs' hd' F).mpr h
  obtain ⟨c, he⟩ := expansion_pure s d hs hd hf hc
  refine ⟨c, fun x => ?_⟩
  exact (toStandard_eval (fun _ => coordsEquiv s d hs' hd') F
    (fun i => castH (x i))).symm.trans (he x)

/-- One low-degree slot and any number of high-degree slots below determinant degree. -/
theorem marked_expansion_star (t : I) {F : MarkedForm I} (h : StarFixed s d t F)
    (hc : Fintype.card I ≤ 20) :
    ∃ c : Iso.Matching I → ℂ, ∀ x : I → L,
      F (fun i => castH (x i)) = ∑ σ, c σ * ↑(Iso.starDiagram Marked.pair s d t σ x) := by
  have hs' : (s : ℂ) ≠ 0 := by exact_mod_cast hs
  have hd' : (d : ℂ) ≠ 0 := by exact_mod_cast hd
  have hf := (star_fixed_iff s d hs' hd' t F).mpr h
  obtain ⟨c, he⟩ := expansion_star s d hs hd t hf hc
  refine ⟨c, fun x => ?_⟩
  have hv (i : I) : starEquiv s d hs' hd' t i (castH (x i)) =
      if i = t then Y d (x i) else X s d (x i) := by
    unfold starEquiv
    split
    · rw [coordsEquiv_apply, Y, X, Int.cast_one]
    · rfl
  rw [← toStandard_eval (starEquiv s d hs' hd' t) F (fun i => castH (x i))]
  simp only [hv]
  exact he x

end Integral

end IsoFrame.Bridge
