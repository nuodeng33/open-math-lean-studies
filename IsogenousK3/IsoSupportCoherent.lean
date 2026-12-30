import IsoSupportSheaf
import Mathlib.AlgebraicGeometry.Noetherian

/-! Finite modules on affine opens, with the localization condition on principal opens. -/
open AlgebraicGeometry CategoryTheory TopologicalSpace
noncomputable section
namespace IsoSupport
universe u
variable {X Y : Scheme.{u}}

/-- On a locally Noetherian scheme we use the affine description of coherent
    modules: finite sections over each affine and localization on D(r).
    The restriction of r is already a unit on D(r). -/
def Coherent (M : X.Modules) : Prop :=
  ∀ U : X.affineOpens, Module.Finite Γ(X,U) Γ(M,U) ∧
    ∀ r : Γ(X,U),
      (∀ t : Γ(M, X.basicOpen r), ∃ (n : ℕ) (s : Γ(M,U)),
        (X.presheaf.map (homOfLE (X.basicOpen_le r)).op r)^n • t =
          M.presheaf.map (homOfLE (X.basicOpen_le r)).op s) ∧
      (∀ s t : Γ(M,U), M.presheaf.map (homOfLE (X.basicOpen_le r)).op s =
        M.presheaf.map (homOfLE (X.basicOpen_le r)).op t →
        ∃ n : ℕ, r^n • s = r^n • t)

theorem local_sections {U V : Y.Opens} (hU : IsAffineOpen U) (r : Γ(Y,U))
    (hV : V = Y.basicOpen r) (i : V ⟶ U) :
    (∀ t : Γ(Y,V), ∃ (n : ℕ) (s : Γ(Y,U)),
        (Y.presheaf.map i.op r)^n * t = Y.presheaf.map i.op s) ∧
    (∀ s t : Γ(Y,U), Y.presheaf.map i.op s = Y.presheaf.map i.op t →
      ∃ n : ℕ, r^n * s = r^n * t) := by
  subst V
  have := hU.isLocalization_basicOpen r
  rw [Subsingleton.elim i (homOfLE (Y.basicOpen_le r))]
  constructor
  · intro t
    obtain ⟨n,s,h⟩ := IsLocalization.Away.surj r t
    exact ⟨n,s,(mul_comm _ _).trans h⟩
  · exact fun _ _ h => IsLocalization.Away.exists_of_eq r h

theorem coherent_pushUnit (f : Y ⟶ X) [IsClosedImmersion f] : Coherent (pushUnit f) := by
  intro U
  constructor
  · let e : Γ(pushUnit f,U) := (1 : Γ(Y, f ⁻¹ᵁ U.val))
    apply Module.Finite.of_surjective (LinearMap.toSpanSingleton Γ(X,U) Γ(pushUnit f,U) e)
    intro t
    obtain ⟨r,hr⟩ := f.app_surjective U.val U.2 t
    exact ⟨r, show f.app U.val r * 1 = t from (mul_one _).trans hr⟩
  intro r
  let j := homOfLE (X.basicOpen_le r)
  let i := (Opens.map f.base).map j
  obtain ⟨hs,he⟩ := local_sections (U.2.preimage f) (f.app U.val r) (f.preimage_basicOpen r) i
  constructor
  · intro t
    obtain ⟨n,s,h⟩ := hs t
    refine ⟨n,s,?_⟩
    change f.app _ ((X.presheaf.map j.op r)^n) * (show Γ(Y, f ⁻¹ᵁ X.basicOpen r) from t) = Y.presheaf.map i.op s
    rw [map_pow, ← CommRingCat.comp_apply, f.naturality, CommRingCat.comp_apply]
    exact h
  · intro s t h
    obtain ⟨n,hn⟩ := he s t h
    refine ⟨n, ?_⟩
    change f.app _ (r^n) * (show Γ(Y, f ⁻¹ᵁ U.val) from s) = f.app _ (r^n) * (show Γ(Y, f ⁻¹ᵁ U.val) from t)
    rw [map_pow]
    exact hn

theorem coherent_structure (x : X) : Coherent (structureOf x) :=
  coherent_pushUnit (idealOf x).subschemeι

end IsoSupport
